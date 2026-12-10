/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Ref

/-!
# The arithmetic modulus search and small-factor test

The modulus search `aksRRef` and the small-factor test `smallFactorRef` of the arithmetic AKS
test `aksRef` compute the modulus `aksR` and the small-factor condition `HasSmallFactor` of the
AKS test `aksTest`.
-/

public section

namespace Cslib.Algorithms.Lean.AKS.Ref

/-- **The power loop.** `orderLoop n r k x` is true exactly when $x n^j \bmod r \ne 1$ for
every $j$ with $1 \le j \le k$. -/
theorem orderLoop_eq_true_iff (n r k x : ℕ) :
    orderLoop n r k x = true ↔ ∀ j, 1 ≤ j → j ≤ k → x * n ^ j % r ≠ 1 := by
  induction k generalizing x with
  | zero =>
    simp only [orderLoop, true_iff]
    intro j h1 h2
    omega
  | succ k ih =>
    rw [orderLoop]
    split_ifs with h
    · simp only [false_iff, not_forall]
      exact ⟨1, le_rfl, by omega, by simpa using h⟩
    · rw [ih]
      constructor
      · intro H j h1 h2
        rcases Nat.lt_or_ge j 2 with hj | hj
        · obtain rfl : j = 1 := by omega
          simpa using h
        · have := H (j - 1) (by omega) (by omega)
          rwa [Nat.mod_mul_mod, mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)] at this
      · intro H j h1 h2
        have := H (j + 1) (by omega) (by omega)
        rwa [Nat.mod_mul_mod, mul_assoc, ← pow_succ']

/-- **The arithmetic modulus test.** `goodRef n r` decides `IsGoodModulus n r`. -/
theorem goodRef_eq_decide (n r : ℕ) : goodRef n r = decide (IsGoodModulus n r) := by
  rw [Bool.eq_iff_iff, goodRef, orderLoop_eq_true_iff, decide_eq_true_iff, IsGoodModulus]
  simp only [one_mul, Finset.mem_Icc, and_imp]

/-- **The arithmetic modulus search.** `findR` computes `aksRAux`. -/
theorem findR_eq_aksRAux (n fuel r : ℕ) : findR n fuel r = aksRAux n fuel r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ k ih => simp [findR, aksRAux, goodRef_eq_decide, ih]

/-- **The arithmetic AKS modulus.** `aksRRef n` is the AKS modulus `aksR n`. -/
theorem aksRRef_eq_aksR (n : ℕ) : aksRRef n = aksR n := findR_eq_aksRAux _ _ _

/-- **The modulus search moves up.** The bounded search for an AKS modulus starting from $r$
returns a number at least $r$. -/
theorem le_aksRAux (n fuel r : ℕ) : r ≤ aksRAux n fuel r := by
  induction fuel generalizing r with
  | zero => exact le_rfl
  | succ k ih =>
    rw [aksRAux]; split_ifs
    · exact le_rfl
    · exact (Nat.le_succ r).trans (ih _)

/-- **The arithmetic small-factor test.** `smallFactorRef n r` is true exactly when some $a$ with
$2 \le a \le \min(r, n - 1)$ has $\gcd(a, n) > 1$. -/
theorem smallFactorRef_eq_true_iff (n r : ℕ) :
    smallFactorRef n r = true ↔ HasSmallFactor n r := by
  rw [smallFactorRef, HasSmallFactor, List.any_eq_true]
  simp only [List.mem_range'_1, decide_eq_true_eq, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, ⟨h1, by omega⟩, h3⟩
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, ⟨h1, by omega⟩, h3⟩

end Cslib.Algorithms.Lean.AKS.Ref
