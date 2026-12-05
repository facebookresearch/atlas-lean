/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.BirthDeathComparison
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the comparison with a birth–death chain

* The symmetric gambler's ruin on `{0, 1, 2, 3}` (up and down with probability `1 / 2` from the
  interior states): its fixation probability from `1` is `1 / 3`, both as the unique solution of
  the first-step equations (`BirthDeathChain.eq_fixationProb_of_up_pos`) and from the closed
  form `S 1 / S 3` (`BirthDeathChain.fixationProb_eq_scale_div`), and it increases with the
  initial state (`BirthDeathChain.fixationProb_le_succ_of_down_pos`).
* The comparison bounds (`BirthDeathChain.fixationProb_comp_le_of_comparison`,
  `BirthDeathChain.le_fixationProb_comp_of_comparison`) for the lazy walk on `{0, 1, 2}` that moves
  from `1` up with probability `1 / 2` and down with probability `1 / 4`: its probability of
  absorption at `2` from `1`, which is `2 / 3` (`Matrix.limUnder_pow_apply_eq_of_harmonic`), lies
  between the fixation probabilities `1 / 2` and `3 / 4` of the birth–death chains with up and
  down weights `1 / 4, 1 / 4` and `3 / 4, 1 / 4` at `1`.
-/

namespace MathlibExtTest.Probability.MarkovChain.BirthDeathComparison

open Filter Matrix MathlibExt.Probability

-- The symmetric gambler's ruin on `{0, 1, 2, 3}`.
private noncomputable def half (i : ℕ) : ℝ := if 0 < i ∧ i < 3 then 1 / 2 else 0

private theorem half_le : ∀ i ≤ 3, 0 ≤ half i ∧ 0 ≤ half i ∧ half i + half i ≤ 1 := by
  intro i _
  unfold half
  split_ifs <;> norm_num

-- From `1`, the symmetric gambler's ruin reaches `3` with probability `1 / 3`.
example : BirthDeathChain.fixationProb half half 3 1 = 1 / 3 := by
  have h := BirthDeathChain.eq_fixationProb_of_up_pos half_le (by simp [half]) (by simp [half])
    (by simp [half]) (by simp [half]) (fun i hi0 hi3 => by simp [half, hi0, hi3])
    (ψ := fun i => (i : ℝ) / 3) (by simp) (by norm_num) (fun i hi0 hi3 => ?_) (i := 1)
    (by norm_num)
  · norm_num at h
    exact h.symm
  · interval_cases i <;> norm_num [half]

-- The closed form `S i / S N` (the source's formula (4)) for the symmetric gambler's ruin:
-- `S 1 / S 3 = 1 / (1 + 1 + 1)`.
example : BirthDeathChain.fixationProb half half 3 1 = 1 / 3 := by
  rw [BirthDeathChain.fixationProb_eq_scale_div (by norm_num) half_le
    (fun m hm0 hm3 => ⟨by simp [half, hm0, hm3], by simp [half, hm0, hm3]⟩) (by simp [half])
    (by simp [half]) (by simp [half]) (by simp [half]) (by norm_num)]
  simp [BirthDeathChain.scale, BirthDeathChain.rho, half, Finset.sum_range_succ,
    Finset.prod_range_succ]
  norm_num

-- The fixation probability increases with the initial state.
example : BirthDeathChain.fixationProb half half 3 1 ≤ BirthDeathChain.fixationProb half half 3 2 :=
  BirthDeathChain.fixationProb_le_succ_of_down_pos half_le (by simp [half]) (by simp [half])
    (by simp [half]) (by simp [half]) (fun i hi0 hi3 => by simp [half, hi0, hi3]) 1

-- The lazy walk on `{0, 1, 2}`: from `1`, up with probability `1 / 2`, down with `1 / 4`.
private noncomputable def lazy : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 / 4, 1 / 4, 1 / 2; 0, 0, 1]

private theorem lazy_mem : lazy ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [lazy]
  · fin_cases i <;> norm_num [lazy, Fin.sum_univ_three]

private theorem lazy_reach : ∀ x ∉ ({0, 2} : Set (Fin 3)),
    ∃ n, ∃ z ∈ ({0, 2} : Set (Fin 3)), 0 < (lazy ^ n) x z := by
  intro x hx
  have hx1 : x = 1 := by
    fin_cases x <;> simp_all
  subst hx1
  exact ⟨1, 2, by simp, by norm_num [lazy]⟩

private theorem lazy_skipFree :
    ∀ x y : Fin 3, lazy x y ≠ 0 → (y : ℕ) ≤ x + 1 ∧ (x : ℕ) ≤ y + 1 := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [lazy]

-- The probability that the lazy walk is absorbed at `2`.
private noncomputable def u (x : Fin 3) : ℝ := limUnder atTop fun n => (lazy ^ n) x 2

private theorem u_harmonic : ∀ x ∉ ({0, 2} : Set (Fin 3)), u x = ∑ y, lazy x y * u y :=
  fun x _ => limUnder_pow_apply_eq_sum_of_absorbing lazy_mem (by norm_num [lazy]) x

private theorem u_zero : u 0 = 0 :=
  limUnder_pow_apply_eq_zero_of_absorbing lazy_mem (by norm_num [lazy]) (by decide)

private theorem u_two : u 2 = 1 :=
  limUnder_pow_apply_self_of_absorbing lazy_mem (by norm_num [lazy])

-- The birth–death chain on `{0, 1, 2}` with up weight `p` and down weight `q` at `1`.
private noncomputable def at1 (p : ℝ) (i : ℕ) : ℝ := if i = 1 then p else 0

private theorem at1_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    ∀ i ≤ 2, 0 ≤ at1 p i ∧ 0 ≤ at1 q i ∧ at1 p i + at1 q i ≤ 1 := by
  intro i _
  unfold at1
  split_ifs <;> norm_num [hp, hq, hpq]

-- Its fixation probability from `1` is `p / (p + q)`.
private theorem fixationProb_at1 {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    BirthDeathChain.fixationProb (at1 p) (at1 q) 2 1 = p / (p + q) := by
  have hpq' : 0 < p + q := by linarith
  have h := BirthDeathChain.eq_fixationProb_of_up_pos (at1_le hp.le hq hpq) (by simp [at1])
    (by simp [at1]) (by simp [at1]) (by simp [at1])
    (fun i hi0 hi2 => by rw [show i = 1 by omega]; simpa [at1] using hp)
    (ψ := fun i => if i = 0 then 0 else if i = 1 then p / (p + q) else 1) (by simp) (by simp)
    (fun i hi0 hi2 => ?_) (i := 1) (by norm_num)
  · simpa using h.symm
  · obtain rfl : i = 1 := by omega
    simp only [at1, ite_true, one_ne_zero, ite_false, Nat.reduceAdd, Nat.sub_self]
    norm_num
    field_simp
    ring

private theorem eq_one_of_not_mem {x : Fin 3} (hx : x ∉ ({0, 2} : Set (Fin 3))) : x = 1 := by
  fin_cases x <;> simp_all

-- From `1`, the lazy walk is absorbed at `2` with probability `2 / 3`, the unique solution of the
-- first-step equation `u 1 = u 0 / 4 + u 1 / 4 + u 2 / 2` with `u 0 = 0` and `u 2 = 1`.
example : u 1 = 2 / 3 := by
  have h := limUnder_pow_apply_eq_of_harmonic lazy_mem (B := {0, 2})
    (by rintro b (rfl | rfl) <;> norm_num [lazy]) lazy_reach (z := 2) (by simp)
    (φ := ![0, 2 / 3, 1]) (fun x hx => ?_) (by simp) (fun b hb hb2 => ?_) 1
  · simpa [u] using h
  · obtain rfl := eq_one_of_not_mem hx
    norm_num [lazy, Fin.sum_univ_three]
  · rcases hb with rfl | rfl
    · simp
    · exact absurd rfl hb2

-- The boundary values of a birth–death chain on `{0, 1, 2}` with weights vanishing at `0` and `2`
-- agree with those of `u`.
private theorem boundary {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    ∀ z ∈ ({0, 2} : Set (Fin 3)),
      BirthDeathChain.fixationProb (at1 p) (at1 q) 2 (z : ℕ) = u z := by
  rintro z (rfl | rfl)
  · rw [u_zero]
    exact BirthDeathChain.fixationProb_zero (by norm_num) (at1_le hp hq hpq) (by simp [at1])
      (by simp [at1]) (by simp [at1]) (by simp [at1])
  · rw [u_two]
    exact BirthDeathChain.fixationProb_self (at1_le hp hq hpq) (by simp [at1]) (by simp [at1])
      (by simp [at1]) (by simp [at1])

-- Lower bound: compared with the chain with up and down weights `1 / 4` at `1`, the lazy walk
-- is absorbed at `2` from `1` with probability at least `1 / 2`.
example : (1 : ℝ) / 2 ≤ u 1 := by
  have h := BirthDeathChain.fixationProb_comp_le_of_comparison lazy_mem lazy_reach
    (at1_le (p := 1 / 4) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num))
    (by simp [at1]) (by simp [at1]) (by simp [at1]) (by simp [at1])
    (fun i hi0 hi2 => by rw [show i = 1 by omega]; norm_num [at1]) (κ := fun y => (y : ℕ))
    lazy_skipFree
    (fun x hx => by
      obtain rfl := eq_one_of_not_mem hx
      norm_num [Finset.sum_filter, Fin.sum_univ_three, lazy, at1])
    (fun x hx => by
      obtain rfl := eq_one_of_not_mem hx
      norm_num [Finset.sum_filter, Fin.sum_univ_three, lazy, at1])
    u_harmonic (fun z hz => (boundary (by norm_num) (by norm_num) (by norm_num) z hz).le) 1
  rw [Fin.val_one, fixationProb_at1 (by norm_num) (by norm_num) (by norm_num)] at h
  norm_num at h ⊢
  exact h

-- Upper bound: compared with the chain with up weight `3 / 4` and down weight `1 / 4` at `1`, the
-- lazy walk is absorbed at `2` from `1` with probability at most `3 / 4`.
example : u 1 ≤ 3 / 4 := by
  have h := BirthDeathChain.le_fixationProb_comp_of_comparison lazy_mem lazy_reach
    (at1_le (p := 3 / 4) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num))
    (by simp [at1]) (by simp [at1]) (by simp [at1]) (by simp [at1])
    (fun i hi0 hi2 => by rw [show i = 1 by omega]; norm_num [at1]) (κ := fun y => (y : ℕ))
    lazy_skipFree
    (fun x hx => by
      obtain rfl := eq_one_of_not_mem hx
      norm_num [Finset.sum_filter, Fin.sum_univ_three, lazy, at1])
    (fun x hx => by
      obtain rfl := eq_one_of_not_mem hx
      norm_num [Finset.sum_filter, Fin.sum_univ_three, lazy, at1])
    u_harmonic (fun z hz => (boundary (by norm_num) (by norm_num) (by norm_num) z hz).ge) 1
  rw [Fin.val_one, fixationProb_at1 (by norm_num) (by norm_num) (by norm_num)] at h
  norm_num at h ⊢
  exact h

end MathlibExtTest.Probability.MarkovChain.BirthDeathComparison
