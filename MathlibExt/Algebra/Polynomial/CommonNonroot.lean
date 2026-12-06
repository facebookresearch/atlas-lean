/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# A common nonzero nonroot for a family of polynomials

If `𝔽` is a finite field with more than `(n choose k) * m + 1` elements, then any family of nonzero
polynomials of degree at most `m` indexed by the `k`-subsets of `Fin n` has a common nonzero point
at which none of them vanishes: the polynomial `X * ∏ D, P D` has degree at most
`(n choose k) * m + 1 < |𝔽|`, so it has a nonroot.
-/

@[expose] public section

open Polynomial

namespace Polynomial

/-- Over a finite field with more than `(n choose k) * m + 1` elements, nonzero polynomials of
degree at most `m` indexed by the `k`-subsets of `Fin n` have a common nonzero nonroot. -/
theorem exists_ne_zero_forall_eval_ne_zero_of_choose_mul_add_one_lt_card
    {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {n k m : ℕ}
    (P : {D : Finset (Fin n) // D.card = k} → 𝔽[X])
    (hP : ∀ D, P D ≠ 0)
    (hdeg : ∀ D, (P D).natDegree ≤ m)
    (hcard : Fintype.card 𝔽 > Nat.choose n k * m + 1) :
    ∃ c : 𝔽, c ≠ 0 ∧ ∀ D, (P D).eval c ≠ 0 := by
  classical
  let Q : 𝔽[X] := X * ∏ D, P D
  have hQ : Q ≠ 0 := by
    apply mul_ne_zero
    · exact X_ne_zero
    · exact Finset.prod_ne_zero_iff.mpr fun D _ => hP D
  have hdegprod : (∏ D, P D).natDegree ≤ Nat.choose n k * m := by
    calc
      (∏ D, P D).natDegree ≤ ∑ D, (P D).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _D : {D : Finset (Fin n) // D.card = k}, m :=
        Finset.sum_le_sum fun D _ => hdeg D
      _ = Nat.choose n k * m := by
        simp [Fintype.card_finset_len]
  have hdegQ : Q.natDegree ≤ Nat.choose n k * m + 1 := by
    calc
      Q.natDegree ≤ X.natDegree + (∏ D, P D).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1 + (Nat.choose n k * m) := by
        simpa only [natDegree_X] using Nat.add_le_add_left hdegprod 1
      _ = Nat.choose n k * m + 1 := Nat.add_comm _ _
  have hQcardNat : Fintype.card 𝔽 > Q.natDegree := lt_of_le_of_lt hdegQ hcard
  have hQcard : Cardinal.mk 𝔽 > Q.natDegree := by
    simpa only [Cardinal.mk_fintype, Nat.cast_lt] using hQcardNat
  obtain ⟨c, hc⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card Q hQ hQcard
  refine ⟨c, ?_, ?_⟩
  · intro hc0
    subst c
    simp [Q] at hc
  · intro D hPD
    apply hc
    change Polynomial.eval c (X * ∏ D, P D) = 0
    rw [eval_mul, eval_X]
    apply mul_eq_zero_of_right
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ D) hPD
end Polynomial
