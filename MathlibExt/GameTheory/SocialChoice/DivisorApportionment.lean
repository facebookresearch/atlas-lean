/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Signpost sequences, rounding rules and the divisor apportionment set

A divisor method of apportionment scales nonnegative weights `v₁, …, v_ℓ` (votes, populations)
by a common multiplier `μ > 0` and rounds each scaled weight `μ vⱼ` with a rounding rule. The
rounding rule is given by a signpost sequence `s`: For a positive input strictly between $s(n)$ and
$s(n+1)$ the unique rounded value is $n$. At a positive signpost $s(n)$ the two values are $n-1$ and
$n$; zero always rounds to zero, even when $s(1)=0$. Gaffke and Pukelsheim describe the resulting
apportionment set `A_v(h)` of seat vectors with `h` seats in all, the max–min inequality and the
goal function whose minimizers among the feasible vectors are the apportionments.

## Main definitions

* `IsSignpostSeq s`: `s` is a signpost sequence.
* `roundingRule s t`: the values to which `t` rounds.
* `IsFeasible s v h x`: `x` is a feasible seat vector for the weights `v` and the house size `h`.
* `apportionmentSet s v h`: the apportionment set `A_v(h)`.
* `MaxMinIneq s v x`: the max–min inequality.
* `goalFunction s v x`: the goal function `F_v`.

## Main results

* `IsSignpostSeq.roundingRule_eq`: the rounding rule of a signpost sequence takes one value or
  two consecutive values at every `t ≥ 0`.
* `apportionmentSet_optimality`: under the house size assumption, a feasible seat vector lies in
  the apportionment set exactly when it satisfies the max–min inequality, and exactly when it
  minimizes the goal function over the feasible seat vectors; the apportionment set is nonempty.
* `exists_ne_mem_apportionmentSet_iff`: an apportionment is not the only one exactly when its
  max–min inequality holds with equality.

## Implementation notes

* The parties form a finite type `ι`, the weights a real vector `v : ι → ℝ`, and the support of
  `v` is the set of parties with `0 < v j`; the source's weights are nonnegative and not all zero.
* A signpost sequence is nondecreasing, since `s(n) ≤ n ≤ s(n + 1)`. Two elements `m + 2 ≤ m'` of
  `⟦t⟧` would give `s(m' - 1) = s(m') = m' - 1`: one signpost at its upper bound and another at its
  lower bound, which the definition excludes.

## References

* N. Gaffke and F. Pukelsheim, *Divisor methods for proportional representation systems: An
  optimization approach to vector and matrix apportionment problems*, Mathematical Social Sciences
  56 (2008), 166–184 (the version read: the published version, deposited on F. Pukelsheim's
  University of Augsburg page), Sections 2–5 (Theorem 5.1 and Corollary 5.2).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.DivisorApportionment

open Finset

/-- **Signpost sequence.** A sequence `s : ℕ → ℝ` is a signpost sequence when `s(0) = 0`,
`n - 1 ≤ s(n) ≤ n` for every `n ≥ 1`, and there are no `n ≥ 1` and `m ≥ 2` with `s(n) = n` and
`s(m) = m - 1`: no signpost lies at its upper bound while another lies at its lower bound. It is
pervious when `s(1) > 0` and impervious when `s(1) = 0`.

Source: introduced here, for the signpost sequences of N. Gaffke and F. Pukelsheim, *Divisor
methods for proportional representation systems: An optimization approach to vector and matrix
apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version read: the
published version, deposited on F. Pukelsheim's University of Augsburg page), Section 2, where they
are defined with the convention `s(0) = 0`. -/
structure IsSignpostSeq (s : ℕ → ℝ) : Prop where
  zero : s 0 = 0
  mem : ∀ n : ℕ, 1 ≤ n → (n : ℝ) - 1 ≤ s n ∧ s n ≤ n
  not_upper_and_lower : ¬ ∃ n m : ℕ, 1 ≤ n ∧ 2 ≤ m ∧ s n = n ∧ s m = (m : ℝ) - 1

/-- **Rounding rule of a signpost sequence.** For `s : ℕ → ℝ` and a real number `t`,
`roundingRule s t` is `{0}` when `t = 0`, and otherwise the set of natural numbers `n` with
`s(n) ≤ t ≤ s(n + 1)`.

Source: introduced here, for the rounding rule `⟦·⟧` of N. Gaffke and F. Pukelsheim, *Divisor
methods for proportional representation systems: An optimization approach to vector and matrix
apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version read: the
published version, deposited on F. Pukelsheim's University of Augsburg page), Section 2, which is
stated there for signpost sequences and `t ≥ 0`. -/
noncomputable def roundingRule (s : ℕ → ℝ) (t : ℝ) : Set ℕ :=
  if t = 0 then {0} else {n | s n ≤ t ∧ t ≤ s (n + 1)}

variable {ι : Type*} [Fintype ι]

/-- **Feasible seat vector.** For `s : ℕ → ℝ`, weights `v : ι → ℝ` on a finite set of parties, a
house size `h` and a seat vector `x : ι → ℕ`, `IsFeasible s v h x` holds when the seats sum to
`h` and `x` lies in `ℕ^ℓ_v`: when `s(1) > 0`, every party with a seat has positive weight, and
otherwise exactly the parties of positive weight have seats.

Source: introduced here, for the feasible vectors of N. Gaffke and F. Pukelsheim, *Divisor methods
for proportional representation systems: An optimization approach to vector and matrix
apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version read: the
published version, deposited on F. Pukelsheim's University of Augsburg page), Section 3, which is
stated there for signpost sequences, nonnegative weights that are not all zero and house sizes
with the house size assumption (`h ≥ 0` when `s(1) > 0`, and `h` at least the number of parties of
positive weight when `s(1) = 0`). -/
def IsFeasible (s : ℕ → ℝ) (v : ι → ℝ) (h : ℕ) (x : ι → ℕ) : Prop :=
  ∑ j, x j = h ∧ if 0 < s 1 then ∀ j, 0 < x j → 0 < v j else ∀ j, 0 < x j ↔ 0 < v j

/-- **Divisor apportionment set.** For `s : ℕ → ℝ`, weights `v : ι → ℝ` on a finite set of parties
and a house size `h`, `apportionmentSet s v h` is the set `A_v(h)` of seat vectors `x : ι → ℕ` with
`∑ⱼ xⱼ = h` for which some multiplier `μ > 0` has `xⱼ ∈ roundingRule s (μ vⱼ)` for every party
`j`.

Source: introduced here, for the apportionment set `A_v(h)` of N. Gaffke and F. Pukelsheim,
*Divisor methods for proportional representation systems: An optimization approach to vector and
matrix apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version
read: the published version, deposited on F. Pukelsheim's University of Augsburg page), Section 4,
which is stated there for signpost sequences, nonnegative weights that are not all zero and house
sizes with the house size assumption of Section 3. -/
def apportionmentSet (s : ℕ → ℝ) (v : ι → ℝ) (h : ℕ) : Set (ι → ℕ) :=
  {x | ∑ j, x j = h ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ j, x j ∈ roundingRule s (μ * v j)}

/-- **Max–min inequality.** For `s : ℕ → ℝ`, weights `v : ι → ℝ` and a seat vector `x : ι → ℕ`,
`MaxMinIneq s v x` holds when `s(xⱼ) / vⱼ ≤ s(xₖ + 1) / vₖ` for all parties `j` and `k` of positive
weight: the inequality `max_{j ∈ supp v} s(xⱼ)/vⱼ ≤ min_{j ∈ supp v} s(xⱼ + 1)/vⱼ`, written for
each pair of parties.

Source: introduced here, for the max–min inequality of N. Gaffke and F. Pukelsheim, *Divisor
methods for proportional representation systems: An optimization approach to vector and matrix
apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the version read: the
published version, deposited on F. Pukelsheim's University of Augsburg page), Section 4, which is
stated there for signpost sequences, nonnegative weights that are not all zero and feasible
seat vectors. -/
def MaxMinIneq (s : ℕ → ℝ) (v : ι → ℝ) (x : ι → ℕ) : Prop :=
  ∀ j k, 0 < v j → 0 < v k → s (x j) / v j ≤ s (x k + 1) / v k

/-- **Goal function.** For `s : ℕ → ℝ`, weights `v : ι → ℝ` and a seat vector `x : ι → ℕ`,
`goalFunction s v x` is `F_v(x) = ∏_{j : vⱼ > 0} ∏_{n ≤ xⱼ, s(n) > 0} s(n) / vⱼ`, the inner
product running over the natural numbers `n ≤ xⱼ` with `s(n) > 0`; an empty product is `1`.

Source: introduced here, for the goal function `F_v` of problem (V) of N. Gaffke and
F. Pukelsheim, *Divisor methods for proportional representation systems: An optimization approach
to vector and matrix apportionment problems*, Mathematical Social Sciences 56 (2008), 166–184 (the
version read: the published version, deposited on F. Pukelsheim's University of Augsburg page),
Section 5, which is stated there on `ℕ^ℓ_v` for signpost sequences and nonnegative weights that
are not all zero. -/
noncomputable def goalFunction (s : ℕ → ℝ) (v : ι → ℝ) (x : ι → ℕ) : ℝ :=
  ∏ j ∈ univ.filter (fun j => 0 < v j), ∏ n ∈ (range (x j + 1)).filter (fun n => 0 < s n),
    s n / v j

namespace IsSignpostSeq

variable {s : ℕ → ℝ}

private lemma le_succ (hs : IsSignpostSeq s) (n : ℕ) : s n ≤ s (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hs.zero]
    have := (hs.mem 1 le_rfl).1
    norm_num at this
    exact this
  · have h1 := (hs.mem n hn).2
    have h2 := (hs.mem (n + 1) (Nat.le_add_left 1 n)).1
    push_cast at h2
    linarith

private lemma monotone (hs : IsSignpostSeq s) : Monotone s :=
  monotone_nat_of_le_succ hs.le_succ

private lemma exists_lt (hs : IsSignpostSeq s) (t : ℝ) : ∃ m, t < s m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t + 1)
  refine ⟨m + 1, ?_⟩
  have := (hs.mem (m + 1) (Nat.le_add_left 1 m)).1
  push_cast at this
  linarith

-- Two elements of the rounding set differ by at most one.
private lemma le_add_one_of_mem (hs : IsSignpostSeq s) {t : ℝ} (ht : 0 < t) {m m' : ℕ}
    (hm : m ∈ roundingRule s t) (hm' : m' ∈ roundingRule s t) : m' ≤ m + 1 := by
  simp only [roundingRule, ht.ne', ↓reduceIte, Set.mem_ofPred_eq] at hm hm'
  by_contra hlt
  push Not at hlt
  -- `m + 2 ≤ m'`: the signposts `s(m + 1) ≤ s(m' - 1) ≤ s(m')` are all equal to `t`
  obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
  have h1 : s (m + 1) ≤ s k := hs.monotone (by omega)
  have h2 : s k ≤ s (k + 1) := hs.le_succ k
  have hk : 1 ≤ k := by omega
  have e1 : s k = t := by linarith [hm.2, hm'.1]
  have e2 : s (k + 1) = t := by linarith [hm.2, hm'.1]
  have hu := (hs.mem k hk).2
  have hl := (hs.mem (k + 1) (Nat.le_add_left 1 k)).1
  push_cast at hl
  -- `s(k) ≤ k ≤ s(k + 1)` forces `s(k) = k` and `s(k + 1) = k`
  have hsk : s k = k := by linarith
  have hsk1 : s (k + 1) = ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  exact hs.not_upper_and_lower ⟨k, k + 1, hk, by omega, hsk, hsk1⟩

/-- **The rounding rule takes one value or two consecutive values.** Let `s` be a signpost
sequence. For every `t ≥ 0` there is a natural number `n` such that `roundingRule s t` is `{n}` or
`{n, n + 1}`.

Source: N. Gaffke and F. Pukelsheim, *Divisor methods for proportional representation systems: An
optimization approach to vector and matrix apportionment problems*, Mathematical Social Sciences
56 (2008), 166–184 (the version read: the published version, deposited on F. Pukelsheim's
University of Augsburg page), Section 2, where the rounding rule maps `[0, ∞)` into one-element or
two-element sets of integers, the two-element sets being `{n - 1, n}` at the ties `t = s(n) > 0`. -/
theorem roundingRule_eq (hs : IsSignpostSeq s) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, roundingRule s t = {n} ∨ roundingRule s t = {n, n + 1} := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨0, Or.inl (by simp [roundingRule])⟩
  -- the least index whose signpost exceeds `t`
  have hex : ∃ m, t < s m := hs.exists_lt t
  set m₀ := Nat.find hex with hm₀
  have hm₀spec : t < s m₀ := Nat.find_spec hex
  have hm₀pos : 0 < m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h | h
    · rw [h, hs.zero] at hm₀spec
      linarith
    · exact h
  obtain ⟨n, hn⟩ : ∃ n, m₀ = n + 1 := ⟨m₀ - 1, by omega⟩
  have hsn : s n ≤ t := by
    have := Nat.find_min hex (show n < m₀ by omega)
    push Not at this
    exact this
  have hnmem : n ∈ roundingRule s t := by
    simp only [roundingRule, ht.ne', ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨hsn, by rw [← hn]; exact hm₀spec.le⟩
  -- every element of the rounding set is `n - 1` or `n`
  have hle : ∀ m ∈ roundingRule s t, m ≤ n := by
    intro m hm
    simp only [roundingRule, ht.ne', ↓reduceIte, Set.mem_ofPred_eq] at hm
    by_contra hlt
    push Not at hlt
    have : s (n + 1) ≤ s m := hs.monotone (by omega)
    rw [← hn] at this
    linarith [hm.1]
  by_cases hprev : ∃ m ∈ roundingRule s t, m < n
  · obtain ⟨m, hm, hmn⟩ := hprev
    have h1 := hs.le_add_one_of_mem ht hm hnmem
    have hmn' : m + 1 = n := by omega
    refine ⟨m, Or.inr (Set.ext fun k => ⟨fun hk => ?_, fun hk => ?_⟩)⟩
    · have hk1 := hle k hk
      have hk2 := hs.le_add_one_of_mem ht hk hm
      rcases Nat.lt_or_ge k n with h | h
      · have := hs.le_add_one_of_mem ht hk hnmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        left
        omega
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        right
        omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · exact hm
      · rw [hmn']
        exact hnmem
  · push Not at hprev
    refine ⟨n, Or.inl (Set.ext fun k => ⟨fun hk => ?_, fun hk => ?_⟩)⟩
    · have := hle k hk
      have := hprev k hk
      simp only [Set.mem_singleton_iff]
      omega
    · rw [Set.mem_singleton_iff] at hk
      rw [hk]
      exact hnmem

end IsSignpostSeq

/-! ### Optimality of the divisor apportionments -/

section Optimality

variable {s : ℕ → ℝ} {v : ι → ℝ} {h : ℕ}

/-- The factor `∏_{n ≤ z, s(n) > 0} s(n) / w` of one party of weight `w` and `z` seats in the
goal function. -/
private noncomputable def partyFactor (s : ℕ → ℝ) (w : ℝ) (z : ℕ) : ℝ :=
  ∏ n ∈ (range (z + 1)).filter (fun n => 0 < s n), s n / w

private lemma goalFunction_eq_prod (s : ℕ → ℝ) (v : ι → ℝ) (x : ι → ℕ) :
    goalFunction s v x = ∏ j ∈ univ.filter (fun j => 0 < v j), partyFactor s (v j) (x j) := rfl

private lemma partyFactor_pos {w : ℝ} (hw : 0 < w) (z : ℕ) : 0 < partyFactor s w z :=
  Finset.prod_pos fun _ hn => div_pos (mem_filter.1 hn).2 hw

private lemma partyFactor_succ {w : ℝ} {z : ℕ} (hz : 0 < s (z + 1)) :
    partyFactor s w (z + 1) = partyFactor s w z * (s (z + 1) / w) := by
  unfold partyFactor
  rw [prod_filter, prod_filter, prod_range_succ _ (z + 1)]
  simp only [hz, ↓reduceIte]

private lemma IsSignpostSeq.nonneg (hs : IsSignpostSeq s) (n : ℕ) : 0 ≤ s n := by
  rw [← hs.zero]
  exact hs.monotone (Nat.zero_le n)

private lemma IsFeasible.pos_imp {x : ι → ℕ} (hx : IsFeasible s v h x) {j : ι} (hxj : 0 < x j) :
    0 < v j := by
  obtain ⟨-, hx⟩ := hx
  split_ifs at hx
  · exact hx j hxj
  · exact (hx j).1 hxj

private lemma IsFeasible.eq_zero {x : ι → ℕ} (hx : IsFeasible s v h x) {j : ι}
    (hj : ¬ 0 < v j) : x j = 0 :=
  Nat.eq_zero_of_not_pos fun hxj => hj (hx.pos_imp hxj)

private lemma IsFeasible.pos_of_impervious {x : ι → ℕ} (hx : IsFeasible s v h x)
    (h1 : ¬ 0 < s 1) {j : ι} (hj : 0 < v j) : 0 < x j := by
  obtain ⟨-, hx⟩ := hx
  simp only [h1, ↓reduceIte] at hx
  exact (hx j).2 hj

private lemma IsFeasible.sum_filter {x : ι → ℕ} (hx : IsFeasible s v h x) :
    ∑ j ∈ univ.filter (fun j => 0 < v j), x j = h := by
  rw [sum_filter_of_ne fun j _ hj => ?_]
  · exact hx.1
  · by_contra hv
    exact hj (hx.eq_zero hv)

-- At a party of positive weight, the signposts after the seats of a feasible vector are positive.
private lemma pos_of_lt (hs : IsSignpostSeq s) {x : ι → ℕ} (hx : IsFeasible s v h x) {j : ι}
    (hj : 0 < v j) {n : ℕ} (hn : x j < n) : 0 < s n := by
  by_cases h1 : 0 < s 1
  · exact h1.trans_le (hs.monotone (by omega))
  · have hxj := hx.pos_of_impervious h1 hj
    have := (hs.mem n (by omega)).1
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith

-- A feasible vector with the max–min inequality has a positive multiplier.
private lemma exists_multiplier (hs : IsSignpostSeq s) {x : ι → ℕ} (hx : IsFeasible s v h x)
    (hmm : MaxMinIneq s v x) (hS : (univ.filter fun j => 0 < v j).Nonempty) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ j, 0 < v j → s (x j) ≤ μ * v j ∧ μ * v j ≤ s (x j + 1) := by
  obtain ⟨k, hk, hmin⟩ := (univ.filter fun j => 0 < v j).exists_min_image
    (fun k => s (x k + 1) / v k) hS
  have hvk : 0 < v k := (mem_filter.1 hk).2
  refine ⟨s (x k + 1) / v k, div_pos (pos_of_lt hs hx hvk (Nat.lt_succ_self _)) hvk,
    fun j hj => ⟨(div_le_iff₀ hj).1 (hmm j k hj hvk), (le_div_iff₀ hj).1 ?_⟩⟩
  exact hmin j (mem_filter.2 ⟨mem_univ j, hj⟩)

private lemma partyFactor_mul_pow_le (hs : IsSignpostSeq s) {w μ : ℝ} (hw : 0 < w) (hμ0 : 0 ≤ μ)
    {a : ℕ} (hpos : ∀ n, a < n → 0 < s n) (hμ : μ * w ≤ s (a + 1)) (d : ℕ) :
    partyFactor s w a * μ ^ d ≤ partyFactor s w (a + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hn : 0 < s (a + d + 1) := hpos _ (by omega)
    have hstep : μ ≤ s (a + d + 1) / w := by
      rw [le_div_iff₀ hw]
      exact hμ.trans (hs.monotone (by omega))
    rw [← add_assoc, partyFactor_succ hn, pow_succ, ← mul_assoc]
    exact mul_le_mul ih hstep hμ0 (partyFactor_pos hw _).le

private lemma partyFactor_le_mul_pow (hs : IsSignpostSeq s) {w μ : ℝ} (hw : 0 < w) (hμ0 : 0 ≤ μ)
    {b d : ℕ} (hpos : ∀ n, b < n → 0 < s n) (hμ : s (b + d) ≤ μ * w) :
    partyFactor s w (b + d) ≤ partyFactor s w b * μ ^ d := by
  suffices ∀ e ≤ d, partyFactor s w (b + e) ≤ partyFactor s w b * μ ^ e from this d le_rfl
  intro e
  induction e with
  | zero => intro _; simp
  | succ e ih =>
    intro he
    have hn : 0 < s (b + e + 1) := hpos _ (by omega)
    have hstep : s (b + e + 1) / w ≤ μ := by
      rw [div_le_iff₀ hw]
      exact (hs.monotone (by omega)).trans hμ
    rw [← add_assoc, partyFactor_succ hn, pow_succ, ← mul_assoc]
    exact mul_le_mul (ih (by omega)) hstep (div_pos hn hw).le
      (mul_nonneg (partyFactor_pos hw b).le (pow_nonneg hμ0 e))

-- The estimate of the proof of Theorem 5.1, for one party.
private lemma partyFactor_mul_pow_le_of_feasible (hs : IsSignpostSeq s) {x y : ι → ℕ}
    (hx : IsFeasible s v h x) (hy : IsFeasible s v h y) {μ : ℝ} (hμ0 : 0 < μ) {j : ι}
    (hj : 0 < v j) (hlo : s (x j) ≤ μ * v j) (hhi : μ * v j ≤ s (x j + 1)) :
    partyFactor s (v j) (x j) * μ ^ y j ≤ partyFactor s (v j) (y j) * μ ^ x j := by
  rcases le_total (x j) (y j) with hxy | hxy
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxy
    have := partyFactor_mul_pow_le hs hj hμ0.le (fun n hn => pos_of_lt hs hx hj hn) hhi d
    rw [hd, pow_add]
    calc partyFactor s (v j) (x j) * (μ ^ x j * μ ^ d)
        = partyFactor s (v j) (x j) * μ ^ d * μ ^ x j := by ring
      _ ≤ partyFactor s (v j) (x j + d) * μ ^ x j :=
        mul_le_mul_of_nonneg_right this (pow_nonneg hμ0.le _)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxy
    have := partyFactor_le_mul_pow hs hj hμ0.le (fun n hn => pos_of_lt hs hy hj hn)
      (by rw [← hd]; exact hlo)
    rw [hd, pow_add]
    calc partyFactor s (v j) (y j + d) * μ ^ y j
        ≤ partyFactor s (v j) (y j) * μ ^ d * μ ^ y j :=
          mul_le_mul_of_nonneg_right this (pow_nonneg hμ0.le _)
      _ = partyFactor s (v j) (y j) * (μ ^ y j * μ ^ d) := by ring

-- (2) ⇒ (3): the product estimate.
private lemma goalFunction_le (hs : IsSignpostSeq s) {x y : ι → ℕ} (hx : IsFeasible s v h x)
    (hy : IsFeasible s v h y) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ : ∀ j, 0 < v j → s (x j) ≤ μ * v j ∧ μ * v j ≤ s (x j + 1)) :
    goalFunction s v x ≤ goalFunction s v y := by
  have key : ∏ j ∈ univ.filter (fun j => 0 < v j), (partyFactor s (v j) (x j) * μ ^ y j) ≤
      ∏ j ∈ univ.filter (fun j => 0 < v j), (partyFactor s (v j) (y j) * μ ^ x j) :=
    prod_le_prod₀
      (fun j hj => mul_nonneg (partyFactor_pos (mem_filter.1 hj).2 _).le (pow_nonneg hμ0.le _))
      fun j hj => partyFactor_mul_pow_le_of_feasible hs hx hy hμ0 (mem_filter.1 hj).2
        (hμ j (mem_filter.1 hj).2).1 (hμ j (mem_filter.1 hj).2).2
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    hy.sum_filter, hx.sum_filter, ← goalFunction_eq_prod, ← goalFunction_eq_prod] at key
  exact le_of_mul_le_mul_right key (pow_pos hμ0 h)

omit [Fintype ι] in
private lemma prod_mul_prod_eq {T : Finset ι} {j k : ι} (hj : j ∈ T) (hk : k ∈ T)
    (hjk : j ≠ k) {f g : ι → ℝ} (hfg : ∀ i ∈ T, i ≠ j → i ≠ k → f i = g i) :
    (∏ i ∈ T, f i) * (g j * g k) = (∏ i ∈ T, g i) * (f j * f k) := by
  classical
  have hk' : k ∈ T.erase j := mem_erase.2 ⟨hjk.symm, hk⟩
  rw [← mul_prod_erase T f hj, ← mul_prod_erase (T.erase j) f hk', ← mul_prod_erase T g hj,
    ← mul_prod_erase (T.erase j) g hk', prod_congr rfl fun i hi =>
      hfg i (mem_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase (mem_of_mem_erase hi))
        (ne_of_mem_erase hi)]
  ring

omit [Fintype ι] in
private lemma sum_add_sum_eq {T : Finset ι} {j k : ι} (hj : j ∈ T) (hk : k ∈ T)
    (hjk : j ≠ k) {f g : ι → ℕ} (hfg : ∀ i ∈ T, i ≠ j → i ≠ k → f i = g i) :
    (∑ i ∈ T, f i) + (g j + g k) = (∑ i ∈ T, g i) + (f j + f k) := by
  classical
  have hk' : k ∈ T.erase j := mem_erase.2 ⟨hjk.symm, hk⟩
  rw [← add_sum_erase T f hj, ← add_sum_erase (T.erase j) f hk', ← add_sum_erase T g hj,
    ← add_sum_erase (T.erase j) g hk', sum_congr rfl fun i hi =>
      hfg i (mem_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase (mem_of_mem_erase hi))
        (ne_of_mem_erase hi)]
  ring

-- (3) ⇒ (2): an elementary transfer of one seat.
private lemma maxMinIneq_of_le (hs : IsSignpostSeq s) {x : ι → ℕ} (hx : IsFeasible s v h x)
    (hmin : ∀ y, IsFeasible s v h y → goalFunction s v x ≤ goalFunction s v y) :
    MaxMinIneq s v x := by
  classical
  intro j k hj hk
  have hpk : 0 < s (x k + 1) := pos_of_lt hs hx hk (Nat.lt_succ_self _)
  by_cases hsj : s (x j) = 0
  · rw [hsj, zero_div]
    exact div_nonneg (hs.nonneg _) hk.le
  by_cases hjk : j = k
  · subst hjk
    exact div_le_div_of_nonneg_right (hs.le_succ _) hj.le
  have hsj' : 0 < s (x j) := lt_of_le_of_ne (hs.nonneg _) (Ne.symm hsj)
  obtain ⟨z, hz⟩ : ∃ z, x j = z + 1 := by
    refine ⟨x j - 1, ?_⟩
    rcases Nat.eq_zero_or_pos (x j) with h0 | h0
    · rw [h0, hs.zero] at hsj'
      exact absurd hsj' (lt_irrefl 0)
    · omega
  let y : ι → ℕ := fun i => if i = k then x k + 1 else if i = j then z else x i
  have hyk : y k = x k + 1 := by simp [y]
  have hyj : y j = z := by simp [y, hjk]
  have hyo : ∀ i, i ≠ j → i ≠ k → y i = x i := fun i hij hik => by simp [y, hij, hik]
  have hy : IsFeasible s v h y := by
    refine ⟨?_, ?_⟩
    · have := sum_add_sum_eq (mem_univ j) (mem_univ k) hjk (f := x) (g := y)
        fun i _ hij hik => (hyo i hij hik).symm
      rw [hyj, hyk, hz] at this
      have hsum := hx.1
      omega
    · by_cases h1 : 0 < s 1
      · simp only [h1, ↓reduceIte]
        intro i hi
        by_cases hik : i = k
        · rw [hik]
          exact hk
        by_cases hij : i = j
        · rw [hij]
          exact hj
        · rw [hyo i hij hik] at hi
          exact hx.pos_imp hi
      · simp only [h1, ↓reduceIte]
        have hz1 : 1 ≤ z := by
          have hs1 : s 1 = 0 := le_antisymm (not_lt.1 h1) (hs.nonneg 1)
          by_contra hlt
          have hz0 : z = 0 := by omega
          rw [hz, hz0, zero_add, hs1] at hsj'
          exact lt_irrefl 0 hsj'
        intro i
        by_cases hik : i = k
        · rw [hik, hyk]
          exact ⟨fun _ => hk, fun _ => Nat.succ_pos _⟩
        by_cases hij : i = j
        · rw [hij, hyj]
          exact ⟨fun _ => hj, fun _ => by omega⟩
        · rw [hyo i hij hik]
          exact ⟨fun hxi => hx.pos_imp hxi, fun hvi => hx.pos_of_impervious h1 hvi⟩
  have hjS : j ∈ univ.filter (fun i => 0 < v i) := mem_filter.2 ⟨mem_univ j, hj⟩
  have hkS : k ∈ univ.filter (fun i => 0 < v i) := mem_filter.2 ⟨mem_univ k, hk⟩
  have heq := prod_mul_prod_eq hjS hkS hjk (f := fun i => partyFactor s (v i) (x i))
    (g := fun i => partyFactor s (v i) (y i)) fun i _ hij hik => by simp only [hyo i hij hik]
  simp only [← goalFunction_eq_prod] at heq
  rw [hyj, hyk, hz, partyFactor_succ hpk, partyFactor_succ (by rw [← hz]; exact hsj')] at heq
  rw [hz]
  have hFx : 0 < goalFunction s v x := by
    rw [goalFunction_eq_prod]
    exact Finset.prod_pos fun i hi => partyFactor_pos (mem_filter.1 hi).2 _
  have hA : 0 < partyFactor s (v j) z := partyFactor_pos hj z
  have hB : 0 < partyFactor s (v k) (x k) := partyFactor_pos hk (x k)
  have hp : 0 ≤ s (z + 1) / v j := div_nonneg (hs.nonneg _) hj.le
  have key : goalFunction s v x * partyFactor s (v j) z * partyFactor s (v k) (x k) *
        (s (z + 1) / v j) ≤
      goalFunction s v x * partyFactor s (v j) z * partyFactor s (v k) (x k) *
        (s (x k + 1) / v k) :=
    calc _ = goalFunction s v x * (partyFactor s (v j) z * (s (z + 1) / v j) *
          partyFactor s (v k) (x k)) := by ring
      _ ≤ goalFunction s v y * (partyFactor s (v j) z * (s (z + 1) / v j) *
          partyFactor s (v k) (x k)) :=
        mul_le_mul_of_nonneg_right (hmin y hy) (mul_nonneg (mul_nonneg hA.le hp) hB.le)
      _ = goalFunction s v x * (partyFactor s (v j) z * (partyFactor s (v k) (x k) *
          (s (x k + 1) / v k))) := heq.symm
      _ = _ := by ring
  exact le_of_mul_le_mul_left key (mul_pos (mul_pos hFx hA) hB)

-- Members of the apportionment set are feasible.
private lemma isFeasible_of_mem (hs : IsSignpostSeq s) (hv : ∀ j, 0 ≤ v j) {x : ι → ℕ}
    (hx : x ∈ apportionmentSet s v h) : IsFeasible s v h x := by
  obtain ⟨hsum, μ, hμ, hmem⟩ := hx
  have hzero : ∀ j, ¬ 0 < v j → x j = 0 := by
    intro j hj
    have hv0 : v j = 0 := le_antisymm (not_lt.1 hj) (hv j)
    simpa [roundingRule, hv0] using hmem j
  refine ⟨hsum, ?_⟩
  split_ifs with h1
  · intro j hxj
    by_contra hj
    exact absurd (hzero j hj) (Nat.pos_iff_ne_zero.1 hxj)
  · intro j
    refine ⟨fun hxj => by_contra fun hj => absurd (hzero j hj) (Nat.pos_iff_ne_zero.1 hxj),
      fun hj => ?_⟩
    have hs1 : s 1 = 0 := le_antisymm (not_lt.1 h1) (hs.nonneg 1)
    have ht : μ * v j ≠ 0 := (mul_pos hμ hj).ne'
    have hm := hmem j
    simp only [roundingRule, ht, ↓reduceIte, Set.mem_ofPred_eq] at hm
    rcases Nat.eq_zero_or_pos (x j) with h0 | h0
    · rw [h0, zero_add, hs1] at hm
      linarith [hm.2, mul_pos hμ hj]
    · exact h0

-- (1) ⇔ (2) and (2) ⇔ (3), for a feasible vector.
private lemma mem_iff_maxMinIneq (hs : IsSignpostSeq s) (hv : ∀ j, 0 ≤ v j)
    (hS : (univ.filter fun j => 0 < v j).Nonempty) {x : ι → ℕ} (hx : IsFeasible s v h x) :
    x ∈ apportionmentSet s v h ↔ MaxMinIneq s v x := by
  constructor
  · rintro ⟨-, μ, hμ, hmem⟩ j k hj hk
    have hb : ∀ i, 0 < v i → s (x i) ≤ μ * v i ∧ μ * v i ≤ s (x i + 1) := fun i hi => by
      have hm := hmem i
      simp only [roundingRule, (mul_pos hμ hi).ne', ↓reduceIte, Set.mem_ofPred_eq] at hm
      exact hm
    exact ((div_le_iff₀ hj).2 (hb j hj).1).trans ((le_div_iff₀ hk).2 (hb k hk).2)
  · intro hmm
    obtain ⟨μ, hμ, hb⟩ := exists_multiplier hs hx hmm hS
    refine ⟨hx.1, μ, hμ, fun j => ?_⟩
    by_cases hj : 0 < v j
    · simp only [roundingRule, (mul_pos hμ hj).ne', ↓reduceIte, Set.mem_ofPred_eq]
      exact hb j hj
    · have hv0 : v j = 0 := le_antisymm (not_lt.1 hj) (hv j)
      simp [roundingRule, hv0, hx.eq_zero hj]

private lemma maxMinIneq_iff_le (hs : IsSignpostSeq s)
    (hS : (univ.filter fun j => 0 < v j).Nonempty) {x : ι → ℕ} (hx : IsFeasible s v h x) :
    MaxMinIneq s v x ↔ ∀ y, IsFeasible s v h y → goalFunction s v x ≤ goalFunction s v y := by
  refine ⟨fun hmm y hy => ?_, maxMinIneq_of_le hs hx⟩
  obtain ⟨μ, hμ, hb⟩ := exists_multiplier hs hx hmm hS
  exact goalFunction_le hs hx hy hμ hb

-- Under the house size assumption, a feasible vector exists.
private lemma exists_isFeasible (hs : IsSignpostSeq s) {j₀ : ι} (hj₀ : 0 < v j₀)
    (hh : s 1 = 0 → (univ.filter fun j => 0 < v j).card ≤ h) : ∃ x, IsFeasible s v h x := by
  classical
  by_cases h1 : 0 < s 1
  · refine ⟨fun i => if i = j₀ then h else 0, by simp, ?_⟩
    simp only [h1, ↓reduceIte]
    intro i hi
    by_cases hij : i = j₀
    · rw [hij]
      exact hj₀
    · simp [hij] at hi
  · have hc := hh (le_antisymm (not_lt.1 h1) (hs.nonneg 1))
    refine ⟨fun i => (if 0 < v i then 1 else 0) +
      (if i = j₀ then h - (univ.filter fun j => 0 < v j).card else 0), ?_, ?_⟩
    · rw [sum_add_distrib, sum_boole, sum_ite_eq']
      simp only [mem_univ, ↓reduceIte, Nat.cast_id]
      omega
    · simp only [h1, ↓reduceIte]
      intro i
      by_cases hvi : 0 < v i
      · simp [hvi]
      · have hij : i ≠ j₀ := fun e => hvi (e ▸ hj₀)
        simp [hvi, hij]

/-- **Optimality of divisor apportionments.** Let $s$ be a signpost sequence, let $v$ be a vector
of nonnegative weights, not all zero, on a finite set of parties, and let $h$ be a house size
satisfying the house size assumption: when $s(1) = 0$, $h$ is at least the number of parties of
positive weight. A seat vector $x$ gives $x_j \in \mathbb{N}$ seats to each party $j$. It is
feasible when $\sum_j x_j = h$, every party with a seat has positive weight, and, when
$s(1) = 0$, every party of positive weight has a seat. The apportionment set $A_v(h)$ consists of
the seat vectors $x$ with $\sum_j x_j = h$ for which some multiplier $\mu > 0$ has $x_j = 0$ for
every party $j$ with $v_j = 0$ and $s(x_j) \le \mu v_j \le s(x_j + 1)$ for every other party $j$.
The max–min inequality for $x$ is
$\max_{j : v_j > 0} s(x_j)/v_j \le \min_{k : v_k > 0} s(x_k + 1)/v_k$, that is,
$s(x_j)/v_j \le s(x_k + 1)/v_k$ for all parties $j$ and $k$ of positive weight. The goal function
is $F_v(x) = \prod_{j : v_j > 0} \prod_{n \le x_j,\ s(n) > 0} s(n)/v_j$, the inner product running
over the natural numbers $n \le x_j$ with $s(n) > 0$, and an empty product being $1$. Then:

1. for every feasible seat vector $x$, the following are equivalent: $x$ lies in $A_v(h)$; $x$
   satisfies the max–min inequality; and $x$ minimizes $F_v$ over all feasible seat vectors;
2. $A_v(h)$ is the set of feasible seat vectors that minimize $F_v$ over all feasible seat
   vectors;
3. $A_v(h)$ is nonempty.

Source: Theorem 5.1 of N. Gaffke and F. Pukelsheim, *Divisor methods for proportional
representation systems: An optimization approach to vector and matrix apportionment problems*,
Mathematical Social Sciences 56 (2008), 166–184, Section 5 (the version read: the published
version, deposited on F. Pukelsheim's University of Augsburg page), which is stated there for
signpost sequences, nonnegative weights that are not all zero and house sizes with the house size
assumption of Section 3, with parts 2 and 3 from the paragraph after its proof. -/
theorem apportionmentSet_optimality (hs : IsSignpostSeq s) (hv : ∀ j, 0 ≤ v j) (hv0 : v ≠ 0)
    (hh : s 1 = 0 → (univ.filter fun j => 0 < v j).card ≤ h) :
    (∀ x, IsFeasible s v h x →
      (x ∈ apportionmentSet s v h ↔ MaxMinIneq s v x) ∧
        (MaxMinIneq s v x ↔ ∀ y, IsFeasible s v h y → goalFunction s v x ≤ goalFunction s v y)) ∧
      apportionmentSet s v h = {x | IsFeasible s v h x ∧
        ∀ y, IsFeasible s v h y → goalFunction s v x ≤ goalFunction s v y} ∧
      (apportionmentSet s v h).Nonempty := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < v j := by
    by_contra hcon
    push Not at hcon
    exact hv0 (funext fun j => le_antisymm (hcon j) (hv j))
  have hS : (univ.filter fun j => 0 < v j).Nonempty := ⟨j₀, mem_filter.2 ⟨mem_univ j₀, hj₀⟩⟩
  have part1 : ∀ x, IsFeasible s v h x →
      (x ∈ apportionmentSet s v h ↔ MaxMinIneq s v x) ∧
        (MaxMinIneq s v x ↔ ∀ y, IsFeasible s v h y → goalFunction s v x ≤ goalFunction s v y) :=
    fun x hx => ⟨mem_iff_maxMinIneq hs hv hS hx, maxMinIneq_iff_le hs hS hx⟩
  have part2 : apportionmentSet s v h = {x | IsFeasible s v h x ∧
      ∀ y, IsFeasible s v h y → goalFunction s v x ≤ goalFunction s v y} := by
    ext x
    refine ⟨fun hx => ?_, fun ⟨hx, hmin⟩ => ?_⟩
    · have hf := isFeasible_of_mem hs hv hx
      exact ⟨hf, ((part1 x hf).2.1 ((part1 x hf).1.1 hx))⟩
    · exact (part1 x hx).1.2 ((part1 x hx).2.2 hmin)
  refine ⟨part1, part2, ?_⟩
  -- a minimizer of the goal function over the finite set of feasible vectors
  obtain ⟨x₀, hx₀⟩ := exists_isFeasible hs hj₀ hh
  have hle : ∀ y : ι → ℕ, IsFeasible s v h y → ∀ i, y i ≤ h := fun y hy i => by
    rw [← hy.1]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  let T := (Fintype.piFinset fun _ : ι => range (h + 1)).filter (IsFeasible s v h)
  have hmemT : ∀ y, IsFeasible s v h y → y ∈ T := fun y hy =>
    mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le (hle y hy i)), hy⟩
  obtain ⟨x, hxT, hmin⟩ := T.exists_min_image (goalFunction s v) ⟨x₀, hmemT x₀ hx₀⟩
  have hx : IsFeasible s v h x := (mem_filter.1 hxT).2
  rw [part2]
  exact ⟨x, hx, fun y hy => hmin y (hmemT y hy)⟩

-- Of two seat vectors with the same sum, a different one exceeds the other somewhere.
private lemma exists_lt_of_sum_eq {x y : ι → ℕ} (hsum : ∑ i, x i = ∑ i, y i) (hne : x ≠ y) :
    ∃ j, y j < x j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have := sum_lt_sum (fun j _ => hcon j) ⟨i, mem_univ i, lt_of_le_of_ne (hcon i) hi⟩
  rw [hsum] at this
  exact lt_irrefl _ this

/-- **When the divisor apportionment is not unique.** Let $s$ be a signpost sequence, let $v$ be a
vector of nonnegative weights, not all zero, on a finite set of parties, and let $h$ be a house
size satisfying the house size assumption: when $s(1) = 0$, $h$ is at least the number of parties
of positive weight. The apportionment set $A_v(h)$ consists of the seat vectors $y$, giving
$y_j \in \mathbb{N}$ seats to each party $j$, with $\sum_j y_j = h$ for which some multiplier
$\mu > 0$ has $y_j = 0$ for every party $j$ with $v_j = 0$ and $s(y_j) \le \mu v_j \le s(y_j + 1)$
for every other party $j$. Let $x$ lie in $A_v(h)$. Then some member of $A_v(h)$ other than $x$
exists if and only if the max–min inequality for $x$ holds with equality:
$\max_{j : v_j > 0} s(x_j)/v_j = \min_{j : v_j > 0} s(x_j + 1)/v_j$, the maximum and the minimum
running over the parties of positive weight. The house size assumption holds for every house size
$h$ for which $A_v(h)$ has a member, and the proof does not use it.

Source: Corollary 5.2 of N. Gaffke and F. Pukelsheim, *Divisor methods for proportional
representation systems: An optimization approach to vector and matrix apportionment problems*,
Mathematical Social Sciences 56 (2008), 166–184, Section 5 (the version read: the published
version, deposited on F. Pukelsheim's University of Augsburg page), which is stated there for
signpost sequences, nonnegative weights that are not all zero and house sizes with the house size
assumption of Section 3. -/
theorem exists_ne_mem_apportionmentSet_iff (hs : IsSignpostSeq s) (hv : ∀ j, 0 ≤ v j)
    (hv0 : v ≠ 0) (_hh : s 1 = 0 → (univ.filter fun j => 0 < v j).card ≤ h) {x : ι → ℕ}
    (hx : x ∈ apportionmentSet s v h) :
    (∃ y ∈ apportionmentSet s v h, y ≠ x) ↔
      sSup ((fun j => s (x j) / v j) '' {j | 0 < v j}) =
        sInf ((fun j => s (x j + 1) / v j) '' {j | 0 < v j}) := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < v j := by
    by_contra hcon
    push Not at hcon
    exact hv0 (funext fun j => le_antisymm (hcon j) (hv j))
  have hS : (univ.filter fun j => 0 < v j).Nonempty := ⟨j₀, mem_filter.2 ⟨mem_univ j₀, hj₀⟩⟩
  have hxf := isFeasible_of_mem hs hv hx
  have hmm : MaxMinIneq s v x := (mem_iff_maxMinIneq hs hv hS hxf).1 hx
  have hAfin : ((fun j => s (x j) / v j) '' {j | 0 < v j}).Finite := (Set.toFinite _).image _
  have hBfin : ((fun j => s (x j + 1) / v j) '' {j | 0 < v j}).Finite := (Set.toFinite _).image _
  have hAne : ((fun j => s (x j) / v j) '' {j | 0 < v j}).Nonempty := ⟨_, j₀, hj₀, rfl⟩
  have hBne : ((fun j => s (x j + 1) / v j) '' {j | 0 < v j}).Nonempty := ⟨_, j₀, hj₀, rfl⟩
  have hleA : ∀ j, 0 < v j → s (x j) / v j ≤ sSup ((fun j => s (x j) / v j) '' {j | 0 < v j}) :=
    fun j hj => le_csSup hAfin.bddAbove ⟨j, hj, rfl⟩
  have hBle : ∀ j, 0 < v j →
      sInf ((fun j => s (x j + 1) / v j) '' {j | 0 < v j}) ≤ s (x j + 1) / v j :=
    fun j hj => csInf_le hBfin.bddBelow ⟨j, hj, rfl⟩
  have hAB : sSup ((fun j => s (x j) / v j) '' {j | 0 < v j}) ≤
      sInf ((fun j => s (x j + 1) / v j) '' {j | 0 < v j}) := by
    refine csSup_le hAne ?_
    rintro _ ⟨j, hj, rfl⟩
    refine le_csInf hBne ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hmm j k hj hk
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyf := isFeasible_of_mem hs hv hy
    have hmmy := (mem_iff_maxMinIneq hs hv hS hyf).1 hy
    obtain ⟨j, hj⟩ := exists_lt_of_sum_eq (hxf.1.trans hyf.1.symm) (Ne.symm hyx)
    obtain ⟨k, hk⟩ := exists_lt_of_sum_eq (hyf.1.trans hxf.1.symm) hyx
    have hvj : 0 < v j := hxf.pos_imp (by omega)
    have hvk : 0 < v k := hyf.pos_imp (by omega)
    refine le_antisymm hAB ?_
    calc sInf ((fun j => s (x j + 1) / v j) '' {j | 0 < v j})
        ≤ s (x k + 1) / v k := hBle k hvk
      _ ≤ s (y k) / v k := div_le_div_of_nonneg_right (hs.monotone (by omega)) hvk.le
      _ ≤ s (y j + 1) / v j := hmmy k j hvk hvj
      _ ≤ s (x j) / v j := div_le_div_of_nonneg_right (hs.monotone (by omega)) hvj.le
      _ ≤ sSup ((fun j => s (x j) / v j) '' {j | 0 < v j}) := hleA j hvj
  · intro hEq
    obtain ⟨j₁, hj₁, hA1⟩ := hAne.csSup_mem hAfin
    obtain ⟨j₂, hj₂, hB2⟩ := hBne.csInf_mem hBfin
    set M := sSup ((fun j => s (x j) / v j) '' {j | 0 < v j}) with hM
    have hj₁' : (0 : ℝ) < v j₁ := hj₁
    have hj₂' : (0 : ℝ) < v j₂ := hj₂
    have e1 : s (x j₁) = M * v j₁ := (div_eq_iff hj₁'.ne').1 hA1
    have e2 : s (x j₂ + 1) = M * v j₂ := (div_eq_iff hj₂'.ne').1 (hB2.trans hEq.symm)
    have hM0 : 0 < M := by
      have := pos_of_lt hs hxf hj₂' (Nat.lt_succ_self (x j₂))
      rw [e2] at this
      exact pos_of_mul_pos_left this hj₂'.le
    have hsj₁ : 0 < s (x j₁) := by
      rw [e1]
      exact mul_pos hM0 hj₁'
    obtain ⟨z, hz⟩ : ∃ z, x j₁ = z + 1 := by
      refine ⟨x j₁ - 1, ?_⟩
      rcases Nat.eq_zero_or_pos (x j₁) with h0 | h0
      · rw [h0, hs.zero] at hsj₁
        exact absurd hsj₁ (lt_irrefl 0)
      · omega
    have hne : j₁ ≠ j₂ := by
      rintro rfl
      -- `s(x j) = s(x j + 1)` puts one signpost at its upper bound and the next at its lower bound
      have heq : s (z + 1) = s (z + 1 + 1) := by rw [← hz, e1, e2]
      have hu := (hs.mem (z + 1) (Nat.le_add_left 1 z)).2
      have hl := (hs.mem (z + 1 + 1) (Nat.le_add_left 1 _)).1
      push_cast at hu hl
      refine hs.not_upper_and_lower ⟨z + 1, z + 1 + 1, Nat.le_add_left 1 z, by omega, ?_, ?_⟩
      · push_cast
        linarith
      · push_cast
        linarith
    let y : ι → ℕ := fun i => if i = j₂ then x j₂ + 1 else if i = j₁ then z else x i
    have hy2 : y j₂ = x j₂ + 1 := by simp [y]
    have hy1 : y j₁ = z := by simp [y, hne]
    have hyo : ∀ i, i ≠ j₁ → i ≠ j₂ → y i = x i := fun i h1 h2 => by simp [y, h1, h2]
    refine ⟨y, ⟨?_, M, hM0, fun i => ?_⟩, fun h => ?_⟩
    · have := sum_add_sum_eq (mem_univ j₁) (mem_univ j₂) hne (f := x) (g := y)
        fun i _ h1 h2 => (hyo i h1 h2).symm
      rw [hy1, hy2, hz] at this
      have hsum := hxf.1
      omega
    · by_cases h2 : i = j₂
      · rw [h2, hy2]
        simp only [roundingRule, (mul_pos hM0 hj₂').ne', ↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨e2.le, e2 ▸ hs.le_succ _⟩
      by_cases h1 : i = j₁
      · rw [h1, hy1]
        simp only [roundingRule, (mul_pos hM0 hj₁').ne', ↓reduceIte, Set.mem_ofPred_eq]
        rw [← e1, hz]
        exact ⟨hs.le_succ z, le_rfl⟩
      rw [hyo i h1 h2]
      by_cases hvi : 0 < v i
      · simp only [roundingRule, (mul_pos hM0 hvi).ne', ↓reduceIte, Set.mem_ofPred_eq]
        exact ⟨(div_le_iff₀ hvi).1 (hleA i hvi), (le_div_iff₀ hvi).1 (hEq ▸ hBle i hvi)⟩
      · have hv0' : v i = 0 := le_antisymm (not_lt.1 hvi) (hv i)
        simp [roundingRule, hv0', hxf.eq_zero hvi]
    · have := congrFun h j₁
      rw [hy1, hz] at this
      omega

end Optimality

end MathlibExt.GameTheory.SocialChoice.DivisorApportionment
