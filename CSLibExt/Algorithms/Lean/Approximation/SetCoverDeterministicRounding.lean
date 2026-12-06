/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.PrimalDualSetCover
public import CSLibExt.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Rat.Cast.Order
import MathlibExt.Combinatorics.Optimization.SetCoverRounding
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Deterministic rounding for weighted set cover

Let `p : PrimalDualSetCover.Problem E J` be a finite indexed family of sets `p.family j ⊆ E`
with weights `p.weight j ≥ 0`, and let `f = p.frequency` be the largest number of sets that
contain one element. Given an optimal solution `x` of the linear relaxation
$\min \sum_j w_j x_j$ subject to $\sum_{j : i \in S_j} x_j \ge 1$ for every element $i$ and
$x \ge 0$ (`p.FractionalCover`), the rounding algorithm keeps the indices `j` with
`1 / f ≤ x j`, which is `HypergraphThresholdVertexCover.thresholdSet x f`.

* Lemma 1.5, `covers_thresholdSet`: the kept sets cover every element. Only feasibility of `x`
  and `p.frequency ≤ f` are used.
* Theorem 1.6, `cost_thresholdSet_le` and `cost_thresholdSet_le_optimum`: if `0 < f`, the kept
  sets weigh at most `f` times every cover, hence at most `f` times the optimum.
* `exists_lpRounding`: over a nonempty ground set in which every element lies in some set, an
  optimal fractional cover exists (`SetCoverRounding.exists_isMinOn_fractionalCover`), its value is
  `p.relaxationValue`, `f` is positive, and rounding it has all of the above properties.

The proofs go through the incidence hypergraph `incidenceEdges p`, whose vertices are the indices
and whose edges are the sets `{j | i ∈ p.family j}`, so that
`HypergraphThresholdVertexCover.thresholdSet_isVertexCover` and
`HypergraphThresholdVertexCover.thresholdSet_le_any_cover` give the two guarantees. That module
asks for `x ≤ 1`; the relaxation here does not. Capping at one keeps feasibility and optimality
(`isFractionalCover_min_one`, `isOptimalFractionalCover_min_one`) and does not change the threshold
set (`thresholdSet_min_one`).

## Cost of the threshold step

Only the step after the linear program is costed; its exact rational optimum is an input, and
nothing here bounds the time to compute it. With the instance given as a duplicate-free list of
incidences `(i, j)` with `i ∈ p.family j` (`N` entries), `roundingStep` counts the incidences of
each element in `N` ticks, takes the maximum of the `n` counts in `n` ticks and makes one exact
rational comparison `1 ≤ f * x j` for each of the `m` indices: `roundingStep_time` gives
`N + n + m` ticks and `roundingStep_ret` identifies the output with `thresholdSet`. As in
`Cslib.Algorithms.Lean.TimeM`, the ticks are a cost model fixed by the definitions; arithmetic on
rationals and list traversal are not charged further.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press (2011), §1.2, relaxation (1.2), p. 18, and §1.3, Lemma 1.5 and Theorem 1.6,
  pp. 19–20.
-/

open Finset Cslib.Algorithms.Lean.Approximation.PrimalDualSetCover
  Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.SetCoverDeterministicRounding

section Rounding

variable {E J : Type*} [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J]

/-- The incidence hypergraph of a set-cover problem: its vertices are the indices, and each
element `i` gives the edge `{j | i ∈ p.family j}`. -/
def incidenceEdges (p : Problem E J) : Finset (Finset J) :=
  univ.image fun i => ({j | i ∈ p.family j} : Finset J)

/-- An index set covers the problem exactly when it is a vertex cover of the incidence
hypergraph. -/
theorem covers_iff_isVertexCover (p : Problem E J) {I : Finset J} :
    p.Covers I ↔ IsVertexCover (incidenceEdges p) I := by
  constructor
  · rintro h _ ht
    obtain ⟨i, -, rfl⟩ := mem_image.mp ht
    obtain ⟨j, hjI, hj⟩ := h i
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, hjI⟩
  · intro h i
    obtain ⟨j, hj, hjI⟩ := h _ (mem_image_of_mem _ (mem_univ i))
    exact ⟨j, hjI, (mem_filter.mp hj).2⟩

private theorem card_le_frequency (p : Problem E J) :
    ∀ t ∈ incidenceEdges p, t.card ≤ p.frequency := by
  rintro _ ht
  obtain ⟨i, -, rfl⟩ := mem_image.mp ht
  exact le_sup (f := fun i : E => (univ.filter fun j => i ∈ p.family j).card) (mem_univ i)

private theorem fractionalCover_of_isFractionalCover {p : Problem E J} {y : J → ℝ}
    (hy : IsFractionalCover (incidenceEdges p) y) : p.FractionalCover y :=
  ⟨fun j => (hy.1 j).1, fun i => hy.2 _ (mem_image_of_mem _ (mem_univ i))⟩

/-- Capping a fractional cover at one gives a fractional cover of the incidence hypergraph,
whose definition requires every coordinate to be at most one. -/
theorem isFractionalCover_min_one {p : Problem E J} {x : J → ℝ} (hx : p.FractionalCover x) :
    IsFractionalCover (incidenceEdges p) fun j => min (x j) 1 := by
  have hnn (j : J) : 0 ≤ min (x j) 1 := le_min (hx.1 j) zero_le_one
  refine ⟨fun j => ⟨hnn j, min_le_right _ _⟩, ?_⟩
  rintro _ ht
  obtain ⟨i, -, rfl⟩ := mem_image.mp ht
  by_cases h : ∃ j, i ∈ p.family j ∧ 1 ≤ x j
  · obtain ⟨j, hj, hxj⟩ := h
    calc (1 : ℝ) = min (x j) 1 := (min_eq_right hxj).symm
      _ ≤ _ := single_le_sum (f := fun j => min (x j) 1) (fun j _ => hnn j)
          (mem_filter.mpr ⟨mem_univ j, hj⟩)
  · push Not at h
    calc (1 : ℝ) ≤ ∑ j with i ∈ p.family j, x j := hx.2 i
      _ = _ := sum_congr rfl fun j hj => (min_eq_left (h j (mem_filter.mp hj).2).le).symm

/-- If the weights are nonnegative and `x` is an optimal fractional cover, then `x` capped at one
is an optimal fractional cover of the incidence hypergraph. -/
theorem isOptimalFractionalCover_min_one {p : Problem E J} (hw : ∀ j, 0 ≤ p.weight j)
    {x : J → ℝ} (hx : p.FractionalCover x)
    (hmin : ∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j) :
    IsOptimalFractionalCover (incidenceEdges p) p.weight fun j => min (x j) 1 := by
  refine ⟨isFractionalCover_min_one hx, fun y hy => ?_⟩
  calc dotProduct p.weight (fun j => min (x j) 1) ≤ ∑ j, p.weight j * x j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw j)
    _ ≤ ∑ j, p.weight j * y j := hmin y (fractionalCover_of_isFractionalCover hy)

omit [DecidableEq J] in
/-- For `0 < f`, capping at one does not change the threshold set, since `1 / f ≤ 1`. -/
theorem thresholdSet_min_one (x : J → ℝ) {f : ℕ} (hf : 0 < f) :
    thresholdSet (fun j => min (x j) 1) f = thresholdSet x f := by
  have h1 : (f : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hf)
  ext j
  simp [thresholdSet, le_min_iff, h1]

omit [DecidableEq J] in
/-- A problem over a nonempty ground set that has a fractional cover has positive maximum
frequency. -/
theorem frequency_pos [Nonempty E] {p : Problem E J} {x : J → ℝ} (hx : p.FractionalCover x) :
    0 < p.frequency := by
  obtain ⟨i⟩ := ‹Nonempty E›
  refine lt_of_lt_of_le ?_ (le_sup (f := fun i : E => (univ.filter fun j => i ∈ p.family j).card)
    (mem_univ i))
  by_contra! h
  have h0 : (univ.filter fun j => i ∈ p.family j) = ∅ := card_eq_zero.mp (Nat.le_zero.mp h)
  have := hx.2 i
  rw [h0, sum_empty] at this
  linarith

omit [DecidableEq J] in
/-- **Lemma 1.5** (Williamson–Shmoys). If `x` is a fractional cover and every element lies in at
most `f` sets, the sets `j` with `1 / f ≤ x j` cover every element. -/
theorem covers_thresholdSet {p : Problem E J} {x : J → ℝ} {f : ℕ} (hf : p.frequency ≤ f)
    (hx : p.FractionalCover x) : p.Covers (thresholdSet x f) := by
  classical
  rcases Nat.eq_zero_or_pos f with rfl | hf0
  · intro i
    have : Nonempty E := ⟨i⟩
    exact absurd ((frequency_pos hx).trans_le hf) (lt_irrefl 0)
  · rw [covers_iff_isVertexCover, ← thresholdSet_min_one x hf0]
    exact thresholdSet_isVertexCover hf0 (fun t ht => (card_le_frequency p t ht).trans hf)
      (isFractionalCover_min_one hx)

omit [Fintype E] [DecidableEq J] in
/-- **Theorem 1.6, cost bound** (Williamson–Shmoys). If `0 < f`, the weights are nonnegative and
`x` is an optimal fractional cover, the sets `j` with `1 / f ≤ x j` weigh at most `f` times every
cover. -/
theorem cost_thresholdSet_le [Finite E] {p : Problem E J} {x : J → ℝ} {f : ℕ} (hf : 0 < f)
    (hw : ∀ j, 0 ≤ p.weight j) (hx : p.FractionalCover x)
    (hmin : ∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j)
    {I : Finset J} (hI : p.Covers I) : p.cost (thresholdSet x f) ≤ f * p.cost I := by
  classical
  have := Fintype.ofFinite E
  rw [← thresholdSet_min_one x hf]
  exact thresholdSet_le_any_cover hf hw (isOptimalFractionalCover_min_one hw hx hmin)
    ((covers_iff_isVertexCover p).mp hI)

omit [DecidableEq J] in
/-- **Theorem 1.6** (Williamson–Shmoys). If `0 < f`, every element lies in at most `f` sets, the
weights are nonnegative and `x` is an optimal fractional cover, the sets `j` with `1 / f ≤ x j`
weigh at most `f` times the optimum `p.optimum` of the set-cover problem. -/
theorem cost_thresholdSet_le_optimum {p : Problem E J} {x : J → ℝ} {f : ℕ} (hf0 : 0 < f)
    (hf : p.frequency ≤ f) (hw : ∀ j, 0 ≤ p.weight j) (hx : p.FractionalCover x)
    (hmin : ∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j) :
    p.cost (thresholdSet x f) ≤ f * p.optimum := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf0
  rw [← div_le_iff₀' hf']
  refine le_csInf ⟨_, _, covers_thresholdSet hf hx, rfl⟩ ?_
  rintro v ⟨I, hI, rfl⟩
  rw [div_le_iff₀' hf']
  exact cost_thresholdSet_le hf0 hw hx hmin hI

omit [DecidableEq J] in
/-- **Deterministic rounding, end to end** (Williamson–Shmoys §1.3). Over a nonempty finite
ground set in which every element lies in some set, with nonnegative weights, there is an optimal
fractional cover `x`, of value `p.relaxationValue`; the maximum frequency `f` is positive; and the
sets `j` with `1 / f ≤ x j` cover every element and weigh at most `f` times the relaxation value,
at most `f` times every cover and at most `f` times the optimum. -/
theorem exists_lpRounding [Nonempty E] (p : Problem E J) (hw : ∀ j, 0 ≤ p.weight j)
    (hS : ∀ i, ∃ j, i ∈ p.family j) :
    ∃ x : J → ℝ, p.FractionalCover x ∧
      (∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j) ∧
      ∑ j, p.weight j * x j = p.relaxationValue ∧ 0 < p.frequency ∧
      p.Covers (thresholdSet x p.frequency) ∧
      p.cost (thresholdSet x p.frequency) ≤ p.frequency * p.relaxationValue ∧
      (∀ I, p.Covers I → p.cost (thresholdSet x p.frequency) ≤ p.frequency * p.cost I) ∧
      p.cost (thresholdSet x p.frequency) ≤ p.frequency * p.optimum := by
  classical
  obtain ⟨x, hx, hmin'⟩ :=
    MathlibExt.Combinatorics.Optimization.SetCoverRounding.exists_isMinOn_fractionalCover
      p.family p.weight hw hS
  have hmin : ∀ y, p.FractionalCover y → ∑ j, p.weight j * x j ≤ ∑ j, p.weight j * y j :=
    fun y hy => hmin' y hy.1 hy.2
  have hrel : ∑ j, p.weight j * x j = p.relaxationValue := by
    have hleast : IsLeast {v | ∃ y : J → ℝ, p.FractionalCover y ∧ v = ∑ j, p.weight j * y j}
        (∑ j, p.weight j * x j) :=
      ⟨⟨x, hx, rfl⟩, by rintro v ⟨y, hy, rfl⟩; exact hmin y hy⟩
    exact hleast.csInf_eq.symm
  have hpos := frequency_pos hx
  refine ⟨x, hx, hmin, hrel, hpos, covers_thresholdSet le_rfl hx, ?_,
    fun I hI => cost_thresholdSet_le hpos hw hx hmin hI,
    cost_thresholdSet_le_optimum hpos le_rfl hw hx hmin⟩
  rw [← hrel]
  exact thresholdSet_weight_le hpos hw hx.1

end Rounding

/-! ### Cost of the threshold step on incidence lists and exact rationals -/

section Complexity

open Cslib.Algorithms.Lean

/-- One pass over a list of incidences `(i, j)`, counting the incidences of each element; one
tick per incidence. -/
def frequencyPass {E J : Type*} [DecidableEq E] : List (E × J) → TimeM ℕ (E → ℕ)
  | [] => pure fun _ => 0
  | q :: qs => do
      TimeM.tick 1
      let c ← frequencyPass qs
      pure (Function.update c q.1 (c q.1 + 1))

/-- The maximum of a list of natural numbers (`0` for the empty list); one tick per entry. -/
def maxPass : List ℕ → TimeM ℕ ℕ
  | [] => pure 0
  | a :: as => do
      TimeM.tick 1
      let b ← maxPass as
      pure (max a b)

/-- The exact rational threshold test `1 ≤ f * q` on each entry; one tick per entry. -/
def thresholdScan (f : ℕ) : List ℚ → TimeM ℕ (List Bool)
  | [] => pure []
  | q :: qs => do
      TimeM.tick 1
      let bs ← thresholdScan f qs
      pure (decide (1 ≤ (f : ℚ) * q) :: bs)

/-- The threshold step: count the incidences of each of the `n` elements, take their maximum `f`,
then test `1 ≤ f * x j` for each of the `m` indices. -/
def roundingStep {n m : ℕ} (L : List (Fin n × Fin m)) (x : Fin m → ℚ) :
    TimeM ℕ (List Bool) := do
  let c ← frequencyPass L
  let f ← maxPass (List.ofFn c)
  thresholdScan f (List.ofFn x)

private theorem frequencyPass_time {E J : Type*} [DecidableEq E] (L : List (E × J)) :
    (frequencyPass L).time = L.length := by
  induction L with
  | nil => rfl
  | cons q qs ih => simp [frequencyPass, ih, Nat.add_comm]

private theorem frequencyPass_ret {E J : Type*} [DecidableEq E] (L : List (E × J)) (i : E) :
    (frequencyPass L).ret i = L.countP fun q => q.1 = i := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
    simp only [frequencyPass, TimeM.ret_bind, TimeM.ret_pure, List.countP_cons, ← ih]
    by_cases h : i = q.1
    · subst h; simp
    · simp [Function.update_of_ne h, Ne.symm h]

private theorem countP_eq_card {E J : Type*} [Fintype J] [DecidableEq E]
    {S : J → Finset E} {L : List (E × J)} (hnd : L.Nodup)
    (hL : ∀ i j, (i, j) ∈ L ↔ i ∈ S j) (i : E) :
    (L.countP fun q => q.1 = i) = (univ.filter fun j => i ∈ S j).card := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter]
  have : (L.toFinset.filter fun q => q.1 = i) =
      (univ.filter fun j => i ∈ S j).map ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨a, j⟩
    simp only [mem_filter, List.mem_toFinset, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨j, (hL _ _).mp h, rfl⟩
    · rintro ⟨j', hj', ⟨⟩⟩
      exact ⟨(hL _ _).mpr hj', rfl⟩
  simp only [decide_eq_true_eq] at this ⊢
  rw [this, card_map]

private theorem maxPass_time (l : List ℕ) : (maxPass l).time = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [maxPass, ih, Nat.add_comm]

private theorem maxPass_ret (l : List ℕ) : (maxPass l).ret = l.foldr max 0 := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [maxPass, ih]

private theorem foldr_max_ofFn {n : ℕ} (g : Fin n → ℕ) :
    (List.ofFn g).foldr max 0 = univ.sup g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, Fin.univ_succ, sup_cons, sup_map]
    rfl

private theorem thresholdScan_time (f : ℕ) (qs : List ℚ) :
    (thresholdScan f qs).time = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [thresholdScan, ih, Nat.add_comm]

private theorem thresholdScan_ret (f : ℕ) (qs : List ℚ) :
    (thresholdScan f qs).ret = qs.map fun q => decide (1 ≤ (f : ℚ) * q) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [thresholdScan, ih]

private theorem one_le_mul_iff {f : ℕ} (hf : 0 < f) (q : ℚ) :
    1 ≤ (f : ℚ) * q ↔ (f : ℝ)⁻¹ ≤ (q : ℝ) := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  rw [inv_le_iff_one_le_mul₀' hf']
  exact_mod_cast Iff.rfl

/-- The threshold step takes `N + n + m` ticks on `N` incidences, `n` elements and `m` sets. -/
theorem roundingStep_time {n m : ℕ} (L : List (Fin n × Fin m)) (x : Fin m → ℚ) :
    (roundingStep L x).time = L.length + n + m := by
  simp [roundingStep, frequencyPass_time, maxPass_time, thresholdScan_time, Nat.add_assoc]

/-- If `L` lists each incidence `i ∈ p.family j` exactly once and the maximum frequency is
positive, the threshold step returns, for each index `j`, whether `j` lies in
`thresholdSet x p.frequency` for the real cast of the rational vector `x`. -/
theorem roundingStep_ret {n m : ℕ} {p : Problem (Fin n) (Fin m)} {L : List (Fin n × Fin m)}
    (hnd : L.Nodup) (hL : ∀ i j, (i, j) ∈ L ↔ i ∈ p.family j) (hf : 0 < p.frequency)
    (x : Fin m → ℚ) :
    (roundingStep L x).ret =
      List.ofFn fun j => decide (j ∈ thresholdSet (fun i => (x i : ℝ)) p.frequency) := by
  have hc : (frequencyPass L).ret = fun i => (univ.filter fun j => i ∈ p.family j).card := by
    funext i
    rw [frequencyPass_ret, countP_eq_card hnd hL]
  have hmax : (maxPass (List.ofFn (frequencyPass L).ret)).ret = p.frequency := by
    rw [maxPass_ret, hc, foldr_max_ofFn]
    rfl
  simp only [roundingStep, TimeM.ret_bind, hmax, thresholdScan_ret, List.map_ofFn]
  congr 1
  funext j
  simp [thresholdSet, one_le_mul_iff hf]

end Complexity

end Cslib.Algorithms.Lean.Approximation.SetCoverDeterministicRounding
