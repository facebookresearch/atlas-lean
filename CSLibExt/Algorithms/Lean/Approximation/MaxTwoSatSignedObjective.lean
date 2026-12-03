/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxTwoSatRelaxation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The signed MAX-2SAT objective

On a signed rank-one matrix, a literal's polarity times its reference entry is `1` if
it is true and `-1` otherwise. The pair term for two distinct literals uses the product of
these truth signs, since the reference sign squares to `1`.

See Goemans and Williamson, *J. ACM* 42(6) (1995), §7.2.1, pp. 1133–1134.
-/

namespace Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson.Instance

open Finset

variable {n : ℕ} {ι : Type*} [Fintype ι]

private lemma signedLiteral (y : Option (Fin n) → ℝ) (a : Fin n → Bool)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (ha : ∀ i, a i = true ↔ y (some i) = y none)
    (l : Lit n) :
    polarity l.2 * (y none * y (some l.1)) = if a l.1 = l.2 then 1 else -1 := by
  have href : y none * y (some l.1) = polarity (a l.1) := by
    have h := ha l.1
    rcases hy none with h₀ | h₀ <;> rcases hy (some l.1) with hi | hi <;>
      cases hb : a l.1 <;> norm_num [h₀, hi, hb] at h <;> norm_num [h₀, hi, hb, polarity]
  rw [href]
  cases a l.1 <;> cases l.2 <;> norm_num [polarity]

private lemma clauseScore_sign_eq_indicator (y : Option (Fin n) → ℝ) (a : Fin n → Bool)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (ha : ∀ i, a i = true ↔ y (some i) = y none)
    {C : Finset (Lit n)} (hC : C.card ≤ 2) :
    clauseScore (fun i j ↦ y i * y j) C = if MaxSAT.clauseSat a C then 1 else 0 := by
  rcases (show C.card = 0 ∨ C.card = 1 ∨ C.card = 2 by omega) with h | h | h
  · obtain rfl := card_eq_zero.mp h
    simp [clauseScore, MaxSAT.clauseSat]
  · obtain ⟨l, rfl⟩ := card_eq_one.mp h
    simp only [clauseScore, ite_eq_left h, sum_singleton, MaxSAT.clauseSat,
      mem_singleton, exists_eq_left, signedLiteral y a hy ha]
    split <;> norm_num
  · obtain ⟨l, k, hlk, rfl⟩ := card_eq_two.mp h
    have hcard : ({l, k} : Finset (Lit n)).card ≠ 1 := by omega
    have hmem : l ∉ ({k} : Finset (Lit n)) := by simpa only [mem_singleton] using hlk
    have hsq : y none * y none = 1 := by
      rcases hy none with h₀ | h₀ <;> norm_num [h₀]
    have hpair (u v : Lit n) :
        polarity u.2 * polarity v.2 * (y (some u.1) * y (some v.1)) =
          (polarity u.2 * (y none * y (some u.1))) *
          (polarity v.2 * (y none * y (some v.1))) := by
      calc
        _ = (y none * y none) *
              (polarity u.2 * polarity v.2 * (y (some u.1) * y (some v.1))) := by
          rw [hsq, one_mul]
        _ = _ := by ring
    have hsat : MaxSAT.clauseSat a {l, k} ↔ a l.1 = l.2 ∨ a k.1 = k.2 := by
      simp [MaxSAT.clauseSat, or_and_right, exists_or]
    simp only [clauseScore, ite_eq_right hcard, sum_insert hmem, sum_singleton,
      ite_eq_right hlk, ite_eq_right hlk.symm, hpair, signedLiteral y a hy ha, hsat]
    by_cases hl : a l.1 = l.2 <;> by_cases hk : a k.1 = k.2 <;> norm_num [hl, hk]

/-- At signed rank-one matrices, the quadratic objective is the satisfied clause weight.
The Boolean assignment reads a variable as true exactly when its sign equals the reference. -/
public theorem sdpObjective_sign_eq_satisfiedWeight (F : Instance n ι)
    (y : Option (Fin n) → ℝ) (a : Fin n → Bool) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (ha : ∀ i, a i = true ↔ y (some i) = y none) :
    F.sdpObjective (fun i j => y i * y j) = F.satisfiedWeight a := by
  unfold sdpObjective satisfiedWeight
  apply sum_congr rfl
  intro i _
  rw [clauseScore_sign_eq_indicator y a hy ha (F.card_le_two i)]
  split <;> simp

end Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson.Instance
