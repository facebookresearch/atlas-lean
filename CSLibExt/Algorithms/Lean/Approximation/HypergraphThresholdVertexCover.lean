/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Threshold rounding for weighted hypergraph vertex cover

For a finite family of edges of size at most `k`, rounding a feasible fractional cover
at the inclusive threshold `1 / k` hits every edge. A left-to-right scan may discard a
vertex when all its incident edges are already hit. The approximation bound holds in
any scan order; a retained vertex need only witness a new edge *at the time of selection*.

The rank-four case is Algorithm 1 and Theorem 1 of W. Pan, S. I. Wanamaker,
A. M. V. Ah-Fong, H. S. Judelson and S. Lonardi, “Novo&Stitch: accurate reconciliation
of genome assemblies via optical maps”, *Bioinformatics* 34 (2018), §3.1.1,
<https://doi.org/10.1093/bioinformatics/bty255>. We use the inclusive test in Algorithm 1.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover

open scoped BigOperators

variable {V : Type*}

/-- For a finite edge family `E` and vertex set `C`, `IsVertexCover E C` means that
for each `e ∈ E` there is a vertex belonging to both `e` and `C`. -/
def IsVertexCover (E : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ e ∈ E, ∃ v ∈ e, v ∈ C

/-- Given any real vertex weights `w` and finite set `C`, its weight is `∑ v ∈ C, w v`. -/
noncomputable def coverWeight (w : V → ℝ) (C : Finset V) : ℝ := ∑ v ∈ C, w v

/-- For a finite edge family `E`, a real vector `x` is a fractional cover exactly when
`0 ≤ x v ≤ 1` at every vertex and `1 ≤ ∑ v ∈ e, x v` for every `e ∈ E`. -/
def IsFractionalCover (E : Finset (Finset V)) (x : V → ℝ) : Prop :=
  (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ ∀ e ∈ E, 1 ≤ ∑ v ∈ e, x v

/-- For a finite vertex type and real vectors `w, x`, the LP objective is `∑ v, w v * x v`. -/
noncomputable def lpObjective [Fintype V] (w x : V → ℝ) : ℝ := ∑ v, w v * x v

/-- On a finite vertex type, `x` is optimal for `E` with weights `w` exactly when `x`
is a fractional cover and its objective is no greater than that of any fractional cover. -/
def IsOptimalFractionalCover [Fintype V] (E : Finset (Finset V)) (w x : V → ℝ) : Prop :=
  IsFractionalCover E x ∧ ∀ y, IsFractionalCover E y → lpObjective w x ≤ lpObjective w y

/-- For a finite set `C` of vertices with decidable equality, its integral indicator
is the real vector equal to one on `C` and zero outside `C`. -/
def coverIndicator [DecidableEq V] (C : Finset V) (v : V) : ℝ := if v ∈ C then 1 else 0

/-- If `C` covers the finite family `E` on a finite vertex type with decidable equality,
its indicator is a fractional cover of `E` and has objective `coverWeight w C` for any `w`. -/
theorem integral_relaxation [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    {C : Finset V} (hC : IsVertexCover E C) (w : V → ℝ) :
    IsFractionalCover E (coverIndicator C) ∧
      lpObjective w (coverIndicator C) = coverWeight w C := by
  have hbox (v : V) : 0 ≤ coverIndicator C v ∧ coverIndicator C v ≤ 1 := by
    by_cases h : v ∈ C <;> simp [coverIndicator, h]
  refine ⟨⟨hbox, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨v, hv, hvC⟩ := hC e he
    simpa [coverIndicator, hvC] using
      (Finset.single_le_sum (f := coverIndicator C) (fun a _ => (hbox a).1) hv)
  · simp [lpObjective, coverWeight, coverIndicator, mul_ite]

/-- On a finite vertex type, for real `x` and natural `k`, take exactly the vertices `v`
with `1 / k ≤ x v` (including ties). Rounding guarantees below require `0 < k`. -/
noncomputable def thresholdSet [Fintype V] (x : V → ℝ) (k : ℕ) : Finset V :=
  Finset.univ.filter fun v => (1 : ℝ) / k ≤ x v

/-- If `0 < k`, every edge in `E` has at most `k` vertices, and `x` is a fractional
cover on a finite vertex type, then `thresholdSet x k` covers every edge in `E`. -/
theorem thresholdSet_isVertexCover [Fintype V] {E : Finset (Finset V)} {x : V → ℝ} {k : ℕ}
    (hk : 0 < k) (hrank : ∀ e ∈ E, e.card ≤ k) (hx : IsFractionalCover E x) :
    IsVertexCover E (thresholdSet x k) := by
  intro e he
  have hsum := hx.2 e he
  have hne : e.Nonempty := by
    by_contra! h
    simp [h, not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)] at hsum
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra! hmiss
  have hlt (v) (hv : v ∈ e) : x v < (1 : ℝ) / k := by
    simpa [thresholdSet] using hmiss v hv
  have hcard : (e.card : ℝ) ≤ k := by exact_mod_cast hrank e he
  exact (not_lt_of_ge hsum) <| calc
    ∑ v ∈ e, x v < ∑ _v ∈ e, (1 : ℝ) / k := Finset.sum_lt_sum_of_nonempty hne hlt
    _ = e.card * ((1 : ℝ) / k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ k * ((1 : ℝ) / k) := mul_le_mul_of_nonneg_right hcard (one_div_nonneg.mpr hk'.le)
    _ = 1 := mul_one_div_cancel hk'.ne'

/-- If `0 < k` and both `w` and `x` are pointwise nonnegative on a finite vertex type,
the weight of `thresholdSet x k` is at most `k * lpObjective w x`. No edge constraints
are needed for this cost bound. -/
theorem thresholdSet_weight_le [Fintype V] {k : ℕ} (hk : 0 < k) {w x : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hx : ∀ v, 0 ≤ x v) :
    coverWeight w (thresholdSet x k) ≤ k * lpObjective w x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold coverWeight lpObjective
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun v => (k : ℝ) * (w v * x v)) ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun v => mul_nonneg hk'.le (mul_nonneg (hw v) (hx v)))
  intro v hv
  have h := (div_le_iff₀ hk').mp (Finset.mem_filter.mp hv).2
  calc
    w v = w v * 1 := (mul_one _).symm
    _ ≤ w v * (x v * k) := mul_le_mul_of_nonneg_left h (hw v)
    _ = k * (w v * x v) := by ac_rfl

/-- On a finite vertex type, if `0 < k`, `w` is pointwise nonnegative, `x` is an optimal
fractional cover of `E` for `w`, and `C` covers `E`, then the threshold weight satisfies
`coverWeight w (thresholdSet x k) ≤ k * coverWeight w C`. -/
theorem thresholdSet_le_any_cover [Fintype V] {E : Finset (Finset V)}
    {w x : V → ℝ} {k : ℕ} (hk : 0 < k) (hw : ∀ v, 0 ≤ w v)
    (hx : IsOptimalFractionalCover E w x) {C : Finset V} (hC : IsVertexCover E C) :
    coverWeight w (thresholdSet x k) ≤ k * coverWeight w C := by
  classical
  obtain ⟨hfeas, hobj⟩ := integral_relaxation hC w
  have h := hx.2 _ hfeas
  rw [hobj] at h
  exact (thresholdSet_weight_le hk hw fun v => (hx.1.1 v).1).trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))

/-- Given a finite family `E` on vertices with decidable equality and any scan list `L`,
start with `∅`. In list order insert `v` exactly when it belongs to some edge in `E`
disjoint from the vertices kept so far. Return the final set of kept vertices. -/
def greedyPrune [DecidableEq V] (E : Finset (Finset V)) (L : List V) : Finset V :=
  L.foldl (fun S v => if ∃ e ∈ E, v ∈ e ∧ Disjoint e S then insert v S else S) ∅

/-- For every finite edge family `E`, scan prefix `L`, and next vertex `v` with decidable
equality, scanning `L ++ [v]` inserts `v` into `greedyPrune E L` if an edge containing `v`
is disjoint from that set, and otherwise returns that set unchanged. -/
theorem greedyPrune_append_singleton [DecidableEq V] (E : Finset (Finset V)) (L : List V)
    (v : V) : greedyPrune E (L ++ [v]) =
      if ∃ e ∈ E, v ∈ e ∧ Disjoint e (greedyPrune E L) then insert v (greedyPrune E L)
      else greedyPrune E L := by
  by_cases h : ∃ e ∈ E, v ∈ e ∧ Disjoint e (greedyPrune E L) <;>
    simp_all only [greedyPrune, List.foldl_append, List.foldl_cons, List.foldl_nil, ↓reduceIte]

/-- For any edge family `E`, prefix `L`, and vertex `v` with decidable equality, the kept
set changes on appending `v` if and only if some `e ∈ E` contains `v` and is disjoint
from the set kept after `L`. This is a step property, not final inclusion-minimality. -/
theorem greedyPrune_changes_iff [DecidableEq V] (E : Finset (Finset V)) (L : List V) (v : V) :
    greedyPrune E (L ++ [v]) ≠ greedyPrune E L ↔
      ∃ e ∈ E, v ∈ e ∧ Disjoint e (greedyPrune E L) := by
  rw [greedyPrune_append_singleton]
  split_ifs with h
  · obtain ⟨e, he, hv, hd⟩ := h
    refine ⟨fun _ => ⟨e, he, hv, hd⟩, fun _ hEq => ?_⟩
    exact Finset.disjoint_left.mp hd hv (hEq ▸ Finset.mem_insert_self v (greedyPrune E L))
  · simp [h]

/-- For any finite edge family `E` on vertices with decidable equality and any scan list
`L` (repetitions allowed), `greedyPrune E L` is a subset of `L.toFinset`. -/
theorem greedyPrune_subset [DecidableEq V] (E : Finset (Finset V)) (L : List V) :
    greedyPrune E L ⊆ L.toFinset := by
  induction L using List.reverseRecOn with
  | nil => simp [greedyPrune]
  | append_singleton L v ih =>
    rw [greedyPrune_append_singleton]
    rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
      Finset.union_singleton]
    split_ifs
    · exact Finset.insert_subset_insert _ ih
    · exact ih.trans (Finset.subset_insert _ _)

private theorem disjoint_scan [DecidableEq V] {E : Finset (Finset V)} {e : Finset V}
    (he : e ∈ E) (L : List V) : Disjoint e (greedyPrune E L) → Disjoint e L.toFinset := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L v ih =>
    rw [greedyPrune_append_singleton, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil, Finset.insert_empty, Finset.union_singleton, Finset.disjoint_insert_right]
    split_ifs with h
    · intro hd
      obtain ⟨hv, hL⟩ := Finset.disjoint_insert_right.mp hd
      exact ⟨hv, ih hL⟩
    · intro hd
      exact ⟨fun hv => h ⟨e, he, hv, hd⟩, ih hd⟩

/-- On vertices with decidable equality, if `L.toFinset` covers every edge in the finite
family `E`, then `greedyPrune E L` also covers every edge in `E`, for any scan order. -/
theorem greedyPrune_isVertexCover [DecidableEq V] {E : Finset (Finset V)} {L : List V}
    (hL : IsVertexCover E L.toFinset) : IsVertexCover E (greedyPrune E L) := by
  intro e he
  exact Finset.not_disjoint_iff.mp fun hd =>
    Finset.not_disjoint_iff.mpr (hL e he) (disjoint_scan he L hd)

/-- Given any finite edge family `E`, any list `L` on vertices with decidable equality,
and weights `w` with `0 ≤ w v` for every `v`, the weight of `greedyPrune E L` is at most
the weight of `L.toFinset`. -/
theorem greedyPrune_weight_le [DecidableEq V] (E : Finset (Finset V)) (L : List V)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) : coverWeight w (greedyPrune E L) ≤ coverWeight w L.toFinset :=
  Finset.sum_le_sum_of_subset_of_nonneg (greedyPrune_subset E L) fun v _ _ => hw v

/-- Let `V` be finite with decidable equality, `0 < k`, every `e ∈ E` have at most `k`
vertices, `w` be pointwise nonnegative, `x` be an optimal fractional cover of `E` for `w`,
and `L.toFinset = thresholdSet x k`. Then `greedyPrune E L` covers `E`, and its weight is
at most `k` times that of every vertex cover `C` of `E`. -/
theorem greedyPrune_k_approx [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    {k : ℕ} (hk : 0 < k) (hrank : ∀ e ∈ E, e.card ≤ k) {w x : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hx : IsOptimalFractionalCover E w x) {L : List V} (hL : L.toFinset = thresholdSet x k) :
    IsVertexCover E (greedyPrune E L) ∧
      ∀ C, IsVertexCover E C → coverWeight w (greedyPrune E L) ≤ k * coverWeight w C := by
  refine ⟨greedyPrune_isVertexCover (hL ▸ thresholdSet_isVertexCover hk hrank hx.1), ?_⟩
  intro C hC
  calc
    coverWeight w (greedyPrune E L) ≤ coverWeight w L.toFinset := greedyPrune_weight_le E L hw
    _ = coverWeight w (thresholdSet x k) := congrArg _ hL
    _ ≤ k * coverWeight w C := thresholdSet_le_any_cover hk hw hx hC

/-- Rank four (Pan et al., §3.1.1, Theorem 1): on a finite vertex type with decidable
equality, suppose every `e ∈ E` has at most four vertices, `0 ≤ w v` for every vertex,
`x` is an optimal fractional cover of `E` for `w`, and `L.toFinset = thresholdSet x 4`.
Then the pruned set covers `E` and weighs at most four times every vertex cover of `E`. -/
theorem greedyPrune_four_approx [Fintype V] [DecidableEq V] {E : Finset (Finset V)}
    (hrank : ∀ e ∈ E, e.card ≤ 4) {w x : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hx : IsOptimalFractionalCover E w x) {L : List V} (hL : L.toFinset = thresholdSet x 4) :
    IsVertexCover E (greedyPrune E L) ∧
      ∀ C, IsVertexCover E C → coverWeight w (greedyPrune E L) ≤ 4 * coverWeight w C := by
  simpa using greedyPrune_k_approx (by decide : 0 < 4) hrank hw hx hL

/-- For `0 < k`, on `Fin k` take the single edge `univ` and unit weights. The constant
`1 / k` vector is LP-optimal with objective one. Its threshold set is all `k` vertices
and weighs `k`; some integral cover weighs one and every integral cover weighs at least one.
Thus the factor `k` is attained before pruning, not necessarily after it. -/
theorem singleEdge_tight {k : ℕ} (hk : 0 < k) :
    let E : Finset (Finset (Fin k)) := {Finset.univ}
    let w : Fin k → ℝ := fun _ => 1
    let x : Fin k → ℝ := fun _ => 1 / (k : ℝ)
    IsOptimalFractionalCover E w x ∧ lpObjective w x = 1 ∧
      thresholdSet x k = Finset.univ ∧ (thresholdSet x k).card = k ∧
      coverWeight w (thresholdSet x k) = k ∧
      (∃ C, IsVertexCover E C ∧ coverWeight w C = 1) ∧
      ∀ C, IsVertexCover E C → 1 ≤ coverWeight w C := by
  dsimp only
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsum : (∑ _v : Fin k, (1 : ℝ) / k) = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div_cancel hk'.ne']
  have hobj : lpObjective (fun _ : Fin k => 1) (fun _ => 1 / (k : ℝ)) = 1 := by
    simpa [lpObjective] using hsum
  have hset : thresholdSet (fun _ : Fin k => (1 : ℝ) / k) k = Finset.univ := by
    simp [thresholdSet]
  rw [hset]
  refine ⟨⟨⟨fun _ => ⟨one_div_nonneg.mpr hk'.le, (div_le_iff₀ hk').mpr (by simpa)⟩,
    ?_⟩, ?_⟩, hobj, rfl, Finset.card_fin k, ?_, ?_, ?_⟩
  · simpa using hsum.ge
  · intro y hy
    rw [hobj]
    simpa [lpObjective] using hy.2 Finset.univ (Finset.mem_singleton_self _)
  · simp [coverWeight]
  · let v : Fin k := ⟨0, hk⟩
    exact ⟨{v}, by simp [IsVertexCover], by simp [coverWeight]⟩
  · intro C hC
    obtain ⟨v, _, hv⟩ := hC Finset.univ (Finset.mem_singleton_self _)
    have hc := Finset.one_le_card.mpr (show C.Nonempty from ⟨v, hv⟩)
    simpa [coverWeight] using (Nat.cast_le.mpr hc : ((1 : ℕ) : ℝ) ≤ C.card)

end Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
