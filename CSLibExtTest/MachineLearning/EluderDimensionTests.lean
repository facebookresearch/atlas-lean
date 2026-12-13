/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.EluderDimension
import Mathlib.Tactic.NormNum

/-!
# Tests for the Eluder dimension

The empty list is admissible at every tolerance. On one action with the feature `1 ∈ ℝ¹` and the
class of the two functions `0` and `1`, with parameters `0` and `1`, all the hypotheses of the
linear bound hold with `L = S = 1`: the action alone is `1/2`-independent of the empty list, so
the `1/2`-Eluder dimension is at least `1`, while the action repeated is dependent on
its first copy, so no admissible list has two elements, at any tolerance. The linear bound
then gives finiteness at every positive tolerance and the `O(d log(1/ε))` bound for this class.

For the explicit bound of linear models (`eluderDimension_linear_le`):

* `p = 1`: for this class, with `C_φ = C_θ = 1` and `ε = 1/2`, the `1/2`-Eluder dimension is
  exactly `1`, and the explicit bound applies.
* An empty set of actions, with a negative feature bound `C_φ = -1`: the Eluder dimension is `0`,
  and the explicit bound applies.
* `C_φ C_θ = 0`: for the class of the zero function, with `C_θ = 0`, the Eluder dimension is `0`,
  and the explicit bound reads `3 (e / (e - 1)) log 3 + 1`.
* A negative control for the feature bound `‖φ(x)‖ ≤ C_φ`: with the unbounded features `2^k ∈ ℝ¹`
  on `ℕ` and parameters of norm at most `1`, every list `0, 1, …, n - 1` is admissible at `1/2`,
  so the `1/2`-Eluder dimension is `⊤`.
* A negative control for the parameter bound `‖θ‖ ≤ C_θ`: with the bounded features
  `2^{-k} ∈ ℝ¹` on `ℕ`, of norm at most `1`, and every parameter, every list
  `n - 1, n - 2, …, 0` is admissible at `1/2`, so the `1/2`-Eluder dimension is `⊤`.
-/

namespace CSLibExtTest.MachineLearning.EluderDimension

open Cslib.MachineLearning.EluderDimension
open scoped Topology

/-- The empty list is admissible at every tolerance. -/
example {A : Type} (F : Set (A → ℝ)) (ε : ℝ) : Admissible F ε [] :=
  ⟨ε, le_rfl, fun i ↦ i.elim0⟩

/-- The feature `1 ∈ ℝ¹` of the one action. -/
noncomputable def oneFeature : Unit → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1

/-- The class of the two functions `0` and `1`. -/
def zeroOrOne : Set (Unit → ℝ) := {fun _ ↦ 0, fun _ ↦ 1}

theorem norm_oneFeature_le (a : Unit) : ‖oneFeature a‖ ≤ 1 := by
  simp [oneFeature]

theorem zeroOrOne_linear : ∀ f ∈ zeroOrOne, ∃ ρ : EuclideanSpace ℝ (Fin 1),
    ‖ρ‖ ≤ 1 ∧ ∀ a, f a = inner ℝ (oneFeature a) ρ := by
  intro f hf
  rcases hf with rfl | rfl
  · exact ⟨0, by simp, fun _ ↦ by simp⟩
  · exact ⟨EuclideanSpace.single 0 1, by simp, fun _ ↦ by
      simp [oneFeature]⟩

/-- The action alone is admissible at `1/2`: the functions `1` and `0` agree on the empty list and
differ by `1 > 1/2` at the action. -/
theorem admissible_singleton : Admissible zeroOrOne (1 / 2) [()] := by
  refine ⟨1 / 2, le_rfl, fun i ↦ ?_⟩
  have hi : i.val = 0 := by
    have := i.isLt
    simp only [List.length_singleton] at this
    omega
  intro hdep
  rw [hi] at hdep
  have := hdep (fun _ ↦ 1) (by simp [zeroOrOne]) (fun _ ↦ 0) (by simp [zeroOrOne])
    (by norm_num)
  norm_num at this

/-- So the `1/2`-Eluder dimension is at least `1`. -/
example : 1 ≤ eluderDimension zeroOrOne (1 / 2) :=
  le_sSup ⟨[()], admissible_singleton, by simp⟩

/-- At any tolerance `ε`, no admissible list has two elements: the action repeated is dependent on
its first copy, as `√((f () - g ())²) = |f () - g ()|`. -/
theorem length_le_one {ε : ℝ} (xs : List Unit) (hxs : Admissible zeroOrOne ε xs) :
    xs.length ≤ 1 := by
  obtain ⟨ε', hεε', hind⟩ := hxs
  by_contra h
  push Not at h
  apply hind ⟨1, h⟩
  intro f _ g _ hfg
  have htake : xs.take 1 = [()] := by
    obtain ⟨u, ys, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < xs.length)
    simp
  rw [htake] at hfg
  simpa [Real.sqrt_sq_eq_abs] using hfg

/-- All the hypotheses of the linear bound hold with `d = 1` and `L = S = 1`: the Eluder dimension
of this class is finite at every positive tolerance and `O(log(1/ε))`. -/
example : ∃ C : ℝ, 0 < C ∧ (∀ ε : ℝ, 0 < ε → eluderDimension zeroOrOne ε < ⊤) ∧
    Asymptotics.IsBigOWith C (𝓝[>] (0 : ℝ))
      (fun ε : ℝ ↦ ((eluderDimension zeroOrOne ε).toNat : ℝ))
      (fun ε : ℝ ↦ ((1 : ℕ) : ℝ) * Real.log (1 / ε)) := by
  obtain ⟨C, hC, h⟩ := eluderDimension_linear 1 1 zero_le_one zero_le_one
  exact ⟨C, hC, h Unit 1 oneFeature zeroOrOne norm_oneFeature_le zeroOrOne_linear⟩

/-! ### The explicit bound for linear models -/

/-- `p = 1`: the `1/2`-Eluder dimension of `zeroOrOne` is exactly `1`. -/
theorem eluderDimension_zeroOrOne : eluderDimension zeroOrOne (1 / 2) = 1 := by
  refine le_antisymm (sSup_le fun n ⟨xs, hxs, hn⟩ ↦ ?_)
    (le_sSup ⟨[()], admissible_singleton, by simp⟩)
  rw [hn]
  exact_mod_cast length_le_one xs hxs

/-- `p = 1`: the explicit bound applies to `zeroOrOne` with `C_φ = C_θ = 1` and `ε = 1/2`. -/
example : eluderDimension zeroOrOne (1 / 2) < ⊤ ∧
    ((eluderDimension zeroOrOne (1 / 2)).toNat : ℝ) ≤
      3 * ((1 : ℕ) : ℝ) * (Real.exp 1 / (Real.exp 1 - 1)) *
        Real.log ((1 + (2 * 1 * 1 / (1 / 2)) ^ 2) * 3) + 1 :=
  eluderDimension_linear_le oneFeature zeroOrOne norm_oneFeature_le zeroOrOne_linear
    (by norm_num)

/-- An empty set of actions: every list is empty, and the Eluder dimension is `0`. -/
theorem eluderDimension_empty (F : Set (Empty → ℝ)) (ε : ℝ) : eluderDimension F ε = 0 := by
  refine le_antisymm (sSup_le fun n ⟨xs, _, hn⟩ ↦ ?_) zero_le
  rw [hn]
  cases xs with
  | nil => simp
  | cons x _ => exact x.elim

/-- An empty set of actions with the negative feature bound `C_φ = -1`: the explicit bound applies,
for every class and every parameter bound. -/
example (F : Set (Empty → ℝ)) (Cθ : ℝ)
    (hF : ∀ f ∈ F, ∃ θ : EuclideanSpace ℝ (Fin 2), ‖θ‖ ≤ Cθ ∧
      ∀ x, f x = inner ℝ ((Empty.elim : Empty → EuclideanSpace ℝ (Fin 2)) x) θ)
    {ε : ℝ} (hε : 0 < ε) :
    ((eluderDimension F ε).toNat : ℝ) ≤
      3 * ((2 : ℕ) : ℝ) * (Real.exp 1 / (Real.exp 1 - 1)) *
        Real.log ((1 + (2 * (-1) * Cθ / ε) ^ 2) * 3) + 1 :=
  (eluderDimension_linear_le Empty.elim F (fun x ↦ x.elim) hF hε).2

/-- The class of the zero function. -/
def zeroOnly : Set (Unit → ℝ) := {fun _ ↦ 0}

theorem zeroOnly_linear : ∀ f ∈ zeroOnly, ∃ θ : EuclideanSpace ℝ (Fin 1),
    ‖θ‖ ≤ 0 ∧ ∀ a, f a = inner ℝ (oneFeature a) θ := by
  intro f hf
  rw [Set.mem_singleton_iff.1 hf]
  exact ⟨0, by simp, fun _ ↦ by simp⟩

/-- `C_φ C_θ = 0`: every element is dependent on its predecessors, as the class has one function, so
the Eluder dimension is `0`. -/
theorem eluderDimension_zeroOnly (ε : ℝ) : eluderDimension zeroOnly ε = 0 := by
  refine le_antisymm (sSup_le fun n ⟨xs, hxs, hn⟩ ↦ ?_) zero_le
  rw [hn]
  obtain ⟨ε', hεε', hind⟩ := hxs
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · simp [h0]
  · exfalso
    apply hind ⟨0, hpos⟩
    intro f hf g hg _
    rw [Set.mem_singleton_iff.1 hf, Set.mem_singleton_iff.1 hg, sub_self, abs_zero]
    exact (Real.sqrt_nonneg _).trans ‹_›

/-- `C_φ C_θ = 0`: with `C_θ = 0`, the explicit bound reads `3 (e / (e - 1)) log 3 + 1`. -/
example {ε : ℝ} (hε : 0 < ε) :
    ((eluderDimension zeroOnly ε).toNat : ℝ) ≤
      3 * (Real.exp 1 / (Real.exp 1 - 1)) * Real.log 3 + 1 := by
  have h := (eluderDimension_linear_le oneFeature zeroOnly norm_oneFeature_le zeroOnly_linear
    hε).2
  simpa using h

/-! ### A negative control: unbounded features -/

/-- The unbounded features `2^k ∈ ℝ¹` on `ℕ`. -/
noncomputable def expFeature : ℕ → EuclideanSpace ℝ (Fin 1) :=
  fun k ↦ EuclideanSpace.single 0 (2 ^ k)

/-- The linear class on `expFeature` with parameters of norm at most `1`. -/
def boundedParameters : Set (ℕ → ℝ) :=
  {f | ∃ θ : EuclideanSpace ℝ (Fin 1), ‖θ‖ ≤ 1 ∧ ∀ x, f x = inner ℝ (expFeature x) θ}

lemma inner_single_single (a b : ℝ) :
    inner ℝ (EuclideanSpace.single (0 : Fin 1) a) (EuclideanSpace.single 0 b) = a * b := by
  simp [EuclideanSpace.inner_single_left]

lemma sum_map_range (h : ℕ → ℝ) (i : ℕ) :
    ((List.range i).map h).sum = ∑ j ∈ Finset.range i, h j := by
  induction i with
  | zero => simp
  | succ i ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

lemma sum_sq_le (i : ℕ) :
    ∑ j ∈ Finset.range i, ((3 / 4 : ℝ) * 2 ^ j / 2 ^ i) ^ 2 ≤ 1 / 4 := by
  have h4 : ∀ j : ℕ, ((3 / 4 : ℝ) * 2 ^ j / 2 ^ i) ^ 2 = (9 / 16) * (4 : ℝ) ^ j / 4 ^ i := by
    intro j
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
      ← pow_mul]
    ring_nf
  simp only [h4, ← Finset.sum_div, ← Finset.mul_sum]
  have hg : ∑ j ∈ Finset.range i, (4 : ℝ) ^ j = ((4 : ℝ) ^ i - 1) / 3 := by
    rw [geom_sum_eq (by norm_num)]; ring
  rw [hg, div_le_iff₀ (by positivity)]
  have : (0 : ℝ) < 4 ^ i := by positivity
  nlinarith

/-- Every list `0, 1, …, n - 1` is admissible at `1/2`: the `k`-th element is separated from its
predecessors by the functions `x ↦ (3/4) 2^{x - k}` and `0`, whose parameters `(3/4) 2^{-k}` have
norm at most `1`, as `∑_{j < k} ((3/4) 2^{j - k})² ≤ 1/4 < (3/4)²`. -/
theorem admissible_range (n : ℕ) : Admissible boundedParameters (1 / 2) (List.range n) := by
  refine ⟨1 / 2, le_rfl, fun i ↦ ?_⟩
  intro hdep
  set k := i.val with hk
  have hkn : k < n := by simpa using i.isLt
  have hf : (fun x : ℕ ↦ (3 / 4 : ℝ) * 2 ^ x / 2 ^ k) ∈ boundedParameters := by
    refine ⟨EuclideanSpace.single 0 ((3 / 4) / 2 ^ k), ?_, fun x ↦ ?_⟩
    · simp only [PiLp.norm_single, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      linarith
    · rw [expFeature, inner_single_single]; ring
  have h0 : (fun _ : ℕ ↦ (0 : ℝ)) ∈ boundedParameters :=
    ⟨0, by simp, fun x ↦ by simp⟩
  have := hdep _ hf _ h0 (by
    rw [List.take_range, min_eq_left hkn.le, Real.sqrt_le_left (by norm_num)]
    simp only [sub_zero]
    rw [sum_map_range]
    have := sum_sq_le k
    norm_num at this ⊢
    linarith)
  simp only [List.get_eq_getElem, List.getElem_range, sub_zero] at this
  rw [← hk, mul_div_assoc, div_self (by positivity), mul_one, abs_of_pos (by norm_num)] at this
  norm_num at this

/-- Without a feature bound the Eluder dimension can be infinite: here it is `⊤` at `1/2`. -/
theorem eluderDimension_boundedParameters : eluderDimension boundedParameters (1 / 2) = ⊤ :=
  (ENat.eq_top_iff_forall_ge).2 fun m ↦ le_sSup ⟨List.range m, admissible_range m, by simp⟩

/-! ### A negative control: unbounded parameters -/

/-- The bounded features `2^{-k} ∈ ℝ¹` on `ℕ`. -/
noncomputable def halfFeature : ℕ → EuclideanSpace ℝ (Fin 1) :=
  fun k ↦ EuclideanSpace.single 0 ((1 / 2) ^ k)

theorem norm_halfFeature_le (k : ℕ) : ‖halfFeature k‖ ≤ 1 := by
  simp only [halfFeature, PiLp.norm_single, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

/-- The linear class on `halfFeature` with every parameter. -/
def allParameters : Set (ℕ → ℝ) :=
  {f | ∃ θ : EuclideanSpace ℝ (Fin 1), ∀ x, f x = inner ℝ (halfFeature x) θ}

/-- The list `n - 1, n - 2, …, 0`. -/
def downList (n : ℕ) : List ℕ := (List.range n).map fun j ↦ n - 1 - j

lemma two_pow_mul_half_pow {n j k : ℕ} (hjk : j ≤ k) (hkn : k < n) :
    (2 : ℝ) ^ (n - 1 - k) * (1 / 2) ^ (n - 1 - j) = 2 ^ j / 2 ^ k := by
  have e1 : n - 1 - j = (n - 1 - k) + (k - j) := by omega
  have e2 : k = j + (k - j) := by omega
  rw [e1, one_div_pow, pow_add, mul_one_div, ← div_div, div_self (by positivity)]
  conv_rhs => rw [e2, pow_add, ← div_div, div_self (by positivity)]

/-- Every list `n - 1, …, 0` is admissible at `1/2`: its element `n - 1 - k` is separated from its
predecessors by the functions `x ↦ (3/4) 2^{n-1-k} 2^{-x}` and `0`, whose values at the element
`n - 1 - j` are `(3/4) 2^{j - k}`. The parameters `(3/4) 2^{n-1-k}` are unbounded in `n`. -/
theorem admissible_downList (n : ℕ) : Admissible allParameters (1 / 2) (downList n) := by
  refine ⟨1 / 2, le_rfl, fun i ↦ ?_⟩
  intro hdep
  set k := i.val with hk
  have hkn : k < n := by simpa [downList] using i.isLt
  set c : ℝ := 3 / 4 * 2 ^ (n - 1 - k) with hc
  have hf : (fun x : ℕ ↦ c * (1 / 2) ^ x) ∈ allParameters :=
    ⟨EuclideanSpace.single 0 c, fun x ↦ by
      rw [halfFeature, inner_single_single]; ring⟩
  have h0 : (fun _ : ℕ ↦ (0 : ℝ)) ∈ allParameters := ⟨0, fun x ↦ by simp⟩
  have hval : ∀ j, j ≤ k → c * (1 / 2) ^ (n - 1 - j) = 3 / 4 * 2 ^ j / 2 ^ k := by
    intro j hj
    rw [hc, mul_assoc, two_pow_mul_half_pow hj hkn]
    ring
  have := hdep _ hf _ h0 (by
    rw [downList, ← List.map_take, List.take_range, min_eq_left hkn.le,
      Real.sqrt_le_left (by norm_num), List.map_map]
    simp only [Function.comp_def, sub_zero]
    rw [sum_map_range]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [hval j (Finset.mem_range.1 hj).le]]
    have := sum_sq_le k
    norm_num at this ⊢
    linarith)
  have hget : (downList n).get i = n - 1 - k := by
    rw [List.get_eq_getElem]
    simp only [downList, List.getElem_map, List.getElem_range, hk]
  rw [hget, sub_zero, hval k le_rfl, mul_div_assoc, div_self (by positivity), mul_one,
    abs_of_pos (by norm_num)] at this
  norm_num at this

/-- Without a parameter bound the Eluder dimension can be infinite, also with bounded features:
here it is `⊤` at `1/2`. -/
theorem eluderDimension_allParameters : eluderDimension allParameters (1 / 2) = ⊤ :=
  (ENat.eq_top_iff_forall_ge).2 fun m ↦
    le_sSup ⟨downList m, admissible_downList m, by simp [downList]⟩

end CSLibExtTest.MachineLearning.EluderDimension
