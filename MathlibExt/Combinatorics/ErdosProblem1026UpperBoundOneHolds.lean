/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # Upper bound in Erdős Problem 1026

This module defines monotonic subsequence sums and admissible constants, and proves that
one is an upper bound using decreasing blocks of increasing, nearly equal positive values.

Source: Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang,
1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
-/

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem1026Wanted

/-- The set of sums over the monotonic subsequences of the sequence `x`. -/
def monotonicSubsequenceSums {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  {S | ∃ I : Finset (Fin n),
    (MonotoneOn x ↑I ∨ AntitoneOn x ↑I) ∧ (∑ i ∈ I, x i) = S}

/-- The set of admissible constants `c`. -/
def admissibleConstants : Set ℝ :=
  {c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ,
    Function.Injective x → (∀ i, 0 < x i) →
    ∃ S ∈ monotonicSubsequenceSums x,
      (c - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S}

/-- One is an upper bound on the admissible constants (established). -/
def upperBoundOne : Prop :=
  1 ∈ upperBounds admissibleConstants

private noncomputable def blockValue (k : ℕ) (a : ℝ) (i : Fin (k ^ 2)) : ℝ :=
  1 + a * ((k : ℝ) ^ 2 - k * (i.val / k : ℕ) + (i.val % k : ℕ))

private theorem coordinates_lt (k : ℕ) (hk : 0 < k) (i : Fin (k ^ 2)) :
    i.val / k < k ∧ i.val % k < k := by
  exact ⟨(Nat.div_lt_iff_lt_mul hk).2 (by simpa [pow_two] using i.isLt),
    Nat.mod_lt _ hk⟩

private theorem blockValue_bounds (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 ≤ a)
    (i : Fin (k ^ 2)) : 1 ≤ blockValue k a i ∧
      blockValue k a i ≤ 1 + 2 * a * (k : ℝ) ^ 2 := by
  have hq : ((i.val / k : ℕ) : ℝ) < k := by exact_mod_cast (coordinates_lt k hk i).1
  have hr : ((i.val % k : ℕ) : ℝ) < k := by exact_mod_cast (coordinates_lt k hk i).2
  have hq₀ : (0 : ℝ) ≤ (i.val / k : ℕ) := Nat.cast_nonneg _
  have hr₀ : (0 : ℝ) ≤ (i.val % k : ℕ) := Nat.cast_nonneg _
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs₀ : 0 ≤ (k : ℝ) ^ 2 - k * (i.val / k : ℕ) + (i.val % k : ℕ) := by
    nlinarith
  have hs₁ : (k : ℝ) ^ 2 - k * (i.val / k : ℕ) + (i.val % k : ℕ) ≤
      2 * (k : ℝ) ^ 2 := by nlinarith
  dsimp [blockValue]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg ha hs₀)
  · nlinarith [mul_le_mul_of_nonneg_left hs₁ ha]

private theorem blockValue_injective (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 < a) :
    Function.Injective (blockValue k a) := by
  intro i j hij
  have hi := coordinates_lt k hk i
  have hj := coordinates_lt k hk j
  have hri : ((i.val % k : ℕ) : ℝ) < k := by exact_mod_cast hi.2
  have hrj : ((j.val % k : ℕ) : ℝ) < k := by exact_mod_cast hj.2
  have hri₀ : (0 : ℝ) ≤ (i.val % k : ℕ) := Nat.cast_nonneg _
  have hrj₀ : (0 : ℝ) ≤ (j.val % k : ℕ) := Nat.cast_nonneg _
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 - k * (i.val / k : ℕ) + (i.val % k : ℕ) =
      (k : ℝ) ^ 2 - k * (j.val / k : ℕ) + (j.val % k : ℕ) := by
    dsimp [blockValue] at hij
    exact mul_left_cancel₀ ha.ne' (add_left_cancel hij)
  have hq : i.val / k = j.val / k := by
    rcases lt_trichotomy (i.val / k) (j.val / k) with h | h | h
    · have h' : ((i.val / k : ℕ) : ℝ) + 1 ≤ (j.val / k : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt h
      nlinarith
    · exact h
    · have h' : ((j.val / k : ℕ) : ℝ) + 1 ≤ (i.val / k : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt h
      nlinarith
  have hr : i.val % k = j.val % k := by
    rw [hq] at he
    exact_mod_cast (by linarith [he] : ((i.val % k : ℕ) : ℝ) = (j.val % k : ℕ))
  apply Fin.ext
  have hi' := Nat.mod_add_div i.val k
  have hj' := Nat.mod_add_div j.val k
  rw [hq, hr] at hi'
  exact hi'.symm.trans hj'

private theorem selection_card_le (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 < a)
    (I : Finset (Fin (k ^ 2)))
    (hI : MonotoneOn (blockValue k a) ↑I ∨ AntitoneOn (blockValue k a) ↑I) :
    I.card ≤ k := by
  classical
  have heq (i j : Fin (k ^ 2)) (hq : i.val / k = j.val / k)
      (hr : i.val % k = j.val % k) : i = j := by
    apply Fin.ext
    have hi := Nat.mod_add_div i.val k
    have hj := Nat.mod_add_div j.val k
    rw [hq, hr] at hi
    exact hi.symm.trans hj
  rcases hI with hI | hI
  · calc
      I.card ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin (k ^ 2) ↦ i.val % k)
        · intro i hi
          exact Finset.mem_range.2 (coordinates_lt k hk i).2
        · intro i hi j hj hr
          change i.val % k = j.val % k at hr
          wlog hij : i ≤ j generalizing i j
          · exact (this (i := j) (j := i) hj hi hr.symm (le_of_not_ge hij)).symm
          have hqle := Nat.div_le_div_right (c := k) (show i.val ≤ j.val from hij)
          have hqle' : ((i.val / k : ℕ) : ℝ) ≤ (j.val / k : ℕ) := by exact_mod_cast hqle
          have hx := hI hi hj hij
          dsimp [blockValue] at hx
          rw [hr] at hx
          have hs := (mul_le_mul_iff_of_pos_left ha).1 (le_of_add_le_add_left hx)
          have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
          have hq : i.val / k = j.val / k := by
            have : ((i.val / k : ℕ) : ℝ) = (j.val / k : ℕ) := by nlinarith [hs]
            exact_mod_cast this
          exact heq i j hq hr
      _ = k := Finset.card_range k
  · calc
      I.card ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin (k ^ 2) ↦ i.val / k)
        · intro i hi
          exact Finset.mem_range.2 (coordinates_lt k hk i).1
        · intro i hi j hj hq
          change i.val / k = j.val / k at hq
          wlog hij : i ≤ j generalizing i j
          · exact (this (i := j) (j := i) hj hi hq.symm (le_of_not_ge hij)).symm
          have hx := hI hi hj hij
          dsimp [blockValue] at hx
          rw [hq] at hx
          have hrle : i.val % k ≤ j.val % k := by
            have hi' := Nat.mod_add_div i.val k
            have hj' := Nat.mod_add_div j.val k
            have hij' : i.val ≤ j.val := hij
            rw [hq] at hi'
            omega
          have hrle' : ((i.val % k : ℕ) : ℝ) ≤ (j.val % k : ℕ) := by exact_mod_cast hrle
          have hr : i.val % k = j.val % k := by
            have : ((i.val % k : ℕ) : ℝ) = (j.val % k : ℕ) := by nlinarith
            exact_mod_cast this
          exact heq i j hq hr
      _ = k := Finset.card_range k

/--
Resolved true: All five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner
weighted Erdos-Szekeres theorem (k^2 distinct positive reals summing to 1 have a monotone
subsequence of sum >= 1/k). It gives 1 admissible for all n by padding to the next square with
tiny distinct trailing terms (1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo
follows by downward closure (also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks
of k nearly equal increasing values have every monotone subsequence sum ~1/k, so no c>1 is
admissible. hananiPartition is Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding
matches upstream verbatim. This records external mathematics; no external Lean proof was
replayed or imported by this migration. This target holds: Target upperBoundOne holds. All five
targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner weighted Erdos-Szekeres
theorem (k^2 distinct positive reals summing to 1 have a monotone subsequence of sum >= 1/k). It
gives 1 admissible for all n by padding to the next square with tiny distinct trailing terms
(1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo follows by downward closure
(also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks of k nearly equal increasing
values have every monotone subsequence sum ~1/k, so no c>1 is admissible. hananiPartition is
Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding matches upstream verbatim.
Source: Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang,
1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
-/
public theorem upperBoundOne_holds : upperBoundOne := by
  classical
  change ∀ c ∈ admissibleConstants, c ≤ 1
  intro c hc
  by_contra hcle
  have hc₁ : 1 < c := lt_of_not_ge hcle
  have hε : 0 < (c - 1) / 4 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc ((c - 1) / 4) hε)
  let k := N + 1
  have hk : 0 < k := Nat.succ_pos N
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := hk₀.ne'
  let a := (c - 1) / (8 * (k : ℝ) ^ 2)
  have ha : 0 < a := div_pos (by linarith) (by positivity)
  have hNk : N ≤ k ^ 2 := by dsimp [k]; nlinarith
  obtain ⟨S, hS, hlow⟩ := hN (k ^ 2) hNk (blockValue k a)
    (blockValue_injective k hk a ha)
    (fun i ↦ lt_of_lt_of_le (by norm_num) (blockValue_bounds k hk a ha.le i).1)
  obtain ⟨I, hI, rfl⟩ := hS
  have hcard : (I.card : ℝ) ≤ k := by
    exact_mod_cast selection_card_le k hk a ha I hI
  have htotal : (k : ℝ) ^ 2 ≤ ∑ i, blockValue k a i := by
    calc
      (k : ℝ) ^ 2 = ∑ _i : Fin (k ^ 2), (1 : ℝ) := by simp
      _ ≤ ∑ i, blockValue k a i :=
        Finset.sum_le_sum (fun i _ ↦ (blockValue_bounds k hk a ha.le i).1)
  have hupper : (∑ i ∈ I, blockValue k a i) ≤
      k * (1 + 2 * a * (k : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ _i ∈ I, (1 + 2 * a * (k : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun i _ ↦ (blockValue_bounds k hk a ha.le i).2)
      _ = I.card * (1 + 2 * a * (k : ℝ) ^ 2) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * (1 + 2 * a * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = k := by
    rw [Nat.cast_pow]
    exact Real.sqrt_sq hk₀.le
  rw [hsqrt] at hlow
  have hcoef : 0 ≤ (c - (c - 1) / 4) / (k : ℝ) :=
    div_nonneg (by linarith) hk₀.le
  have hmul := mul_le_mul_of_nonneg_left htotal hcoef
  have hcancel : (c - (c - 1) / 4) / (k : ℝ) * (k : ℝ) ^ 2 =
      (c - (c - 1) / 4) * k := by field_simp
  rw [hcancel] at hmul
  have haeq : 2 * a * (k : ℝ) ^ 2 = (c - 1) / 4 := by
    dsimp [a]
    field_simp; ring
  rw [haeq] at hupper
  have hgap : k * (1 + (c - 1) / 4) < (c - (c - 1) / 4) * k := by
    nlinarith
  exact (not_le_of_gt hgap) ((hmul.trans hlow).trans hupper)

end MathlibExt.Combinatorics.ErdosProblem1026Wanted
