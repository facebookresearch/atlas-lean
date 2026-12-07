/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Uncovered counts for sparse moduli (Erdős Problem 280)

Erdős Problem 280: let `n₁ < n₂ < ⋯` with classes `a_k (mod n_k)` and, for some `ε > 0`, `n_k > (1 +
ε) k log k` for all `k`. Then `#{m < n_k : m ≢ a_i (mod n_i), 1 ≤ i ≤ k} ≠ o(k)`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Functor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.NumberTheory.SparseModuliUncoveredCountErdosProblem280Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #280, https://www.erdosproblems.com/280 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006803 (`EP-280`), dataset ulamai/UnsolvedMath v1.8.0.

The moduli are `n k`, `k ≥ 1` (`n 0` only enters strict monotonicity); `m` ranges over `0 ≤ m <
n_k`, which changes the count by at most one. Compared with the formal-conjectures statement
`ErdosProblems/280.lean` (equivalent; no code imported).
-/

open Filter Asymptotics

open Classical in
/-- The number of `m < n k` lying in none of the classes `a i (mod n i)`, `1 ≤ i ≤ k`. -/
noncomputable def uncoveredBelow (n : ℕ → ℕ) (a : ℕ → ℤ) (k : ℕ) : ℕ :=
  ((Finset.range (n k)).filter fun m => ∀ i ∈ Finset.Icc 1 k, ¬ (m : ℤ) ≡ a i [ZMOD n i]).card

/-- Erdős Problem 280: if `n₁ < n₂ < ⋯` and, for some `ε > 0`, `n_k > (1 + ε) k log k` for all
`k ≥ 1`, then for any residues `a_k` the count `#{m < n_k : m ≢ a_i (mod n_i), 1 ≤ i ≤ k}` is
not `o(k)`. -/
def uncoveredCountNotLittleO : Prop :=
  ∀ (n : ℕ → ℕ) (a : ℕ → ℤ), StrictMono n → ∀ ε : ℝ, 0 < ε →
    (∀ k : ℕ, 1 ≤ k → (1 + ε) * k * Real.log k < n k) →
      ¬ (fun k : ℕ => (uncoveredBelow n a k : ℝ)) =o[atTop] fun k : ℕ => (k : ℝ)

/-- For `k ≥ 1`, `5 k² < 4 · 2ᵏ + 5 k`. For `k ≥ 3` this is `5 k ≤ 2 · 2ᵏ` applied to `k` and then
induction; `k = 1, 2` are checked directly. -/
theorem five_mul_sq_lt_four_two_pow_add (k : ℕ) (hk : 1 ≤ k) :
    5 * (k * k) < 4 * 2 ^ k + 5 * k := by
  have h25 : ∀ j : ℕ, 3 ≤ j → 5 * j ≤ 2 * 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih => rw [pow_succ]; omega
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    by_cases h3 : 3 ≤ k
    · have := h25 k h3
      rw [pow_succ]
      nlinarith
    · interval_cases k <;> norm_num

/-- The growth condition of `uncoveredCountNotLittleO` holds for `n k = 2 ^ k` with `ε = 1 / 4`:
`(1 + 1 / 4) k log k < 2 ^ k` for all `k ≥ 1`. It uses `log k ≤ k - 1`
(`Real.log_le_sub_one_of_pos`) and `5 k² < 4 · 2 ^ k + 5 k`
(`five_mul_sq_lt_four_two_pow_add`). -/
theorem growth_two_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 + (1 / 4 : ℝ)) * k * Real.log k < ((2 ^ k : ℕ) : ℝ) := by
  have h1 : Real.log k ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : (5 * (k * k) : ℕ) < 4 * 2 ^ k + 5 * k := five_mul_sq_lt_four_two_pow_add k hk
  have h2' : (5 : ℝ) * (k * k) < 4 * 2 ^ k + 5 * k := by exact_mod_cast h2
  have hk0 : (0 : ℝ) ≤ k := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 hk0]

/-- `m = 1` lies in none of the classes `a i = 2 ^ (i - 1) + 1 (mod 2 ^ i)`, `i ≥ 1`: the
difference `2 ^ (i - 1)` is not divisible by `2 ^ i`. -/
theorem not_modEq_one (i : ℕ) (hi : 1 ≤ i) :
    ¬ (1 : ℤ) ≡ 2 ^ (i - 1) + 1 [ZMOD ((2 ^ i : ℕ) : ℤ)] := by
  intro h
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Int.modEq_iff_dvd] at h
  have h' : (2 : ℤ) ^ (j + 1) ∣ 2 ^ j := by
    have : (2 : ℤ) ^ j + 1 - 1 = 2 ^ j := by ring
    simpa [this] using h
  have h1 := Int.le_of_dvd (by positivity) h'
  rw [pow_succ] at h1
  have h2 : (0 : ℤ) < 2 ^ j := by positivity
  omega

/-- Every `m < 2 ^ k` other than `1` lies in one of the classes `2 ^ (i - 1) + 1 (mod 2 ^ i)` with
`1 ≤ i ≤ k`. An even `m` lies in the class of `i = 1`. An odd `m ≥ 3` is written
`m = 2 ^ (j + 1) (2 w + 1) + 1` and lies in the class of `i = j + 2`, which is at most `k` because
`2 ^ (j + 1) ≤ m - 1 < 2 ^ k`. -/
theorem exists_modEq_of_ne_one (k m : ℕ) (hk : 1 ≤ k) (hm : m < 2 ^ k) (hne : m ≠ 1) :
    ∃ i, (1 ≤ i ∧ i ≤ k) ∧ (m : ℤ) ≡ 2 ^ (i - 1) + 1 [ZMOD ((2 ^ i : ℕ) : ℤ)] := by
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · refine ⟨1, ⟨le_refl _, hk⟩, ?_⟩
    rw [Int.modEq_iff_dvd]
    subst ht
    exact ⟨1 - (t : ℤ), by push_cast; ring⟩
  · have ht1 : t ≠ 0 := by rintro rfl; omega
    obtain ⟨j, u, ⟨w, hw⟩, hju⟩ := Nat.exists_eq_two_pow_mul_odd ht1
    have hmt : m = 2 ^ (j + 1) * (2 * w + 1) + 1 := by rw [ht, hju, hw]; ring
    have hjk : j + 1 < k := by
      by_contra hcon
      push Not at hcon
      have h1 : 2 ^ k ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) hcon
      have h2 : 2 ^ (j + 1) ≤ 2 ^ (j + 1) * (2 * w + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine ⟨j + 2, ⟨by omega, by omega⟩, ?_⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨-(w : ℤ), ?_⟩
    rw [hmt]
    push_cast
    ring

open Classical in
/-- Membership in the `ℤ`-valued lift of `Finset.range N` that occurs in `uncoveredBelow`. -/
theorem mem_range_lift (N : ℕ) (m : ℤ) : (m ∈ do
        let a ← Finset.range N
        pure (a : ℤ)) ↔ ∃ a : ℕ, a < N ∧ (a : ℤ) = m := by
  simp [Finset.bind_def, Finset.pure_def]

/-- For `n k = 2 ^ k` and `a k = 2 ^ (k - 1) + 1` and `k ≥ 1`, the only `m < 2 ^ k` in none of the
classes is `m = 1`, so `uncoveredBelow n a k = 1`. -/
theorem uncoveredBelow_two_pow (k : ℕ) (hk : 1 ≤ k) :
    uncoveredBelow (fun i => 2 ^ i) (fun i => 2 ^ (i - 1) + 1) k = 1 := by
  rw [uncoveredBelow, Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, mem_range_lift]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hcov⟩
    by_contra hne
    have ha1 : a ≠ 1 := fun h => hne (by simp [h])
    obtain ⟨i, hi, hmod⟩ := exists_modEq_of_ne_one k a hk ha ha1
    exact hcov i hi hmod
  · rintro rfl
    refine ⟨⟨1, Nat.one_lt_two_pow (by omega), by simp⟩, ?_⟩
    intro i hi
    exact not_modEq_one i hi.1

/--
Resolved false, as `erdosproblems.com/280` lists it: `n_k = 2^k` and `a_k = 2^{k-1} + 1` satisfy
the growth condition with `ε = 1 / 4` (Cambie's observation is for `ε = 1`; one `ε > 0` is enough to
refute the statement, and `ε = 1 / 4` is what `growth_two_pow` proves with `log k ≤ k - 1`), and for
`k ≥ 1` the only uncovered `m < 2^k` is `m = 1` (`uncoveredBelow_two_pow`), so the count is
eventually the constant `1`, which is `o(k)`. Source: T. F. Bloom, Erdős Problems, Problem #280,
https://www.erdosproblems.com/280 (status DISPROVED (LEAN)); resolution: S. Cambie, counterexample
recorded on erdosproblems.com/280, n_k = 2^k and a_k = 2^{k-1} + 1 leave only m = 1 uncovered below
n_k, so the count is 1 = o(k), https://www.erdosproblems.com/280.
-/
theorem uncoveredCountNotLittleO_refuted : ¬ uncoveredCountNotLittleO := by
  intro h
  have hmono : StrictMono (fun i : ℕ => 2 ^ i) :=
    fun a b hab => Nat.pow_lt_pow_right (by norm_num) hab
  refine h (fun i => 2 ^ i) (fun i => 2 ^ (i - 1) + 1) hmono (1 / 4) (by norm_num)
    (fun k hk => growth_two_pow k hk) ?_
  have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun k : ℕ => (k : ℝ) :=
    (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto tendsto_natCast_atTop_atTop
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [uncoveredBelow_two_pow k hk]
  simp

end MathlibExt.NumberTheory.SparseModuliUncoveredCountErdosProblem280Wanted
