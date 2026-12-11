/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma termMass {n : ℕ} (J : Finset (Fin n)) (b : BoolCube n) :
    (𝔼 x : BoolCube n, if ∀ i ∈ J, x i = b i then (1 : ℝ) else 0) = 1 / 2 ^ J.card := by
  classical
  let box := Fintype.piFinset (fun i => if i ∈ J then {b i} else univ)
  have eq : (univ.filter fun x : BoolCube n => ∀ i ∈ J, x i = b i) = box := by
    ext x; simp only [mem_filter, mem_univ, true_and, box, Fintype.mem_piFinset]
    constructor <;> intro h i
    · by_cases hi : i ∈ J <;> simp_all
    · intro hi; simpa [hi] using h i
  have count : box.card = 2 ^ (n - J.card) := by
    rw [Fintype.card_piFinset]
    simp_rw [apply_ite card, card_singleton, card_univ, Fintype.card_bool]
    simp [prod_ite, filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ J)]
  rw [expect_eq_sum_div_two_pow, sum_boole, eq, count]
  push_cast
  have hn : n - J.card + J.card = n := Nat.sub_add_cancel (by simpa using J.card_le_univ)
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [← pow_add, hn, one_mul]

open scoped Classical in
/-- **Width truncation of a DNF.** Let a DNF on independent uniform bits have $s$ terms,
each a conjunction of prescribed bit values on distinct coordinates. Delete every term of
width greater than $d$. The resulting width-$d$ DNF disagrees with the original with probability
at most $s/2^{d+1}$, including when there are no terms.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 4.9 and its proof, pp. 95–96, delete long terms to give an
approximation of width $\log_2(s/\varepsilon)$ for $0<\varepsilon\le1$. The explicit error
$s/2^{d+1}$ for an integer cutoff and the empty-family endpoint are proved here. -/
theorem dnf_truncation_error {n s : ℕ} (J : Fin s → Finset (Fin n)) (b : Fin s → BoolCube n)
    (d : ℕ) :
    let sat := fun (t : Fin s) (x : BoolCube n) => ∀ i ∈ J t, x i = b t i
    (𝔼 x, if (∃ t, sat t x) ∧ ¬(∃ t, (J t).card ≤ d ∧ sat t x) then (1 : ℝ) else 0) ≤
      s / 2 ^ (d+1) := by
  classical
  intro sat
  let loss (t : Fin s) (x : BoolCube n) : ℝ := if d < (J t).card ∧ sat t x then 1 else 0
  have pt (x : BoolCube n) : (if (∃ t, sat t x) ∧ ¬(∃ t, (J t).card ≤ d ∧ sat t x) then
      (1 : ℝ) else 0) ≤ ∑ t, loss t x := by
    have nn (t : Fin s) : 0 ≤ loss t x := by dsimp [loss]; split <;> norm_num
    split_ifs with h
    · obtain ⟨t, ht⟩ := h.1
      have wide : d < (J t).card := lt_of_not_ge fun hw => h.2 ⟨t, hw, ht⟩
      simpa [loss, wide, ht] using single_le_sum (fun i _ => nn i) (mem_univ t)
    · exact sum_nonneg fun i _ => nn i
  have each (t) : (𝔼 x, loss t x) ≤ (1 : ℝ) / 2 ^ (d+1) := by
    by_cases wide : d < (J t).card
    · simp only [loss, wide, true_and, sat, termMass]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) wide)
    · simp [loss, wide, le_of_lt]
  calc _ ≤ 𝔼 x, ∑ t, loss t x := expect_le_expect fun x _ => pt x
    _ = _ := expect_sum_comm ..
    _ ≤ ∑ _t : Fin s, (1 : ℝ) / 2 ^ (d+1) := sum_le_sum fun t _ => each t
    _ = _ := by simp [div_eq_mul_inv]

end BooleanCube
