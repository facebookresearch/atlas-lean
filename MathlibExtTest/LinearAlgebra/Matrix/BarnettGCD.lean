/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.BarnettGCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace BarnettGCDTest
open Matrix Polynomial Finset

-- Two polynomials, each leaving a degree-three common factor individually, leave a
-- degree-two common factor together. Counting distinct roots would incorrectly give one.
private noncomputable abbrev F : ℚ[X] := X ^ 3 * (X - C 1)
private noncomputable def aux (i : Fin 2) : ℚ[X] := if i = 0 then X ^ 3 else X ^ 2 * (X - C 1)

private lemma mon : F.Monic := (monic_X.pow _).mul (monic_X_sub_C 1)
private lemma deg : F.natDegree = 4 := by
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _), natDegree_X_sub_C]
  simp

private lemma gcd_degree : (GCDMonoid.gcd F (univ.gcd aux)).natDegree = 2 := by
  let d := GCDMonoid.gcd F (univ.gcd aux)
  have da (i : Fin 2) : d ∣ aux i := (GCDMonoid.gcd_dvd_right ..).trans (gcd_dvd (mem_univ i))
  have diff : aux 0 - aux 1 = X ^ 2 := by simp [aux]; ring
  have div1 : d ∣ X ^ 2 := diff ▸ (da 0).sub (da 1)
  have div2 : (X : ℚ[X]) ^ 2 ∣ d := by
    apply GCDMonoid.dvd_gcd
    · exact ⟨X * (X - C 1), by dsimp [F]; ring⟩
    · apply Finset.dvd_gcd; intro i _; fin_cases i
      · exact ⟨X, by simp [aux, pow_succ]⟩
      · exact ⟨X - C 1, by simp [aux]⟩
  simpa using natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
    (associated_of_dvd_dvd div1 div2))

example : let E : LinearRecurrence ℚ := ⟨F.natDegree, fun i ↦ -F.coeff i⟩
    let C := (MetaMathlibExt.LinearRecurrence.companionMatrix E)ᵀ
    (of fun (i : Fin F.natDegree) (j : Fin 2 × Fin F.natDegree) ↦
      (aeval C (aux j.1)) i j.2).rank = 2 := by
  simpa only [deg, gcd_degree] using rank_horizontal_polynomial_companion F mon aux

-- Adding any multiple of the modulus to an auxiliary polynomial is harmless, even
-- beyond the degree range in the original abstract. Here the sole block is zero.
example : let E : LinearRecurrence ℚ := ⟨F.natDegree, fun i ↦ -F.coeff i⟩
    let C := (MetaMathlibExt.LinearRecurrence.companionMatrix E)ᵀ
    (of fun (i : Fin F.natDegree) (j : Unit × Fin F.natDegree) ↦
      (aeval C (F * X ^ 5)) i j.2).rank = 0 := by
  have gd : (GCDMonoid.gcd F (univ.gcd fun _ : Unit ↦ F * X ^ 5)).natDegree = F.natDegree := by
    apply natDegree_eq_of_degree_eq; apply degree_eq_degree_of_associated
    apply associated_of_dvd_dvd (GCDMonoid.gcd_dvd_left ..)
    exact GCDMonoid.dvd_gcd dvd_rfl (Finset.dvd_gcd fun _ _ ↦ dvd_mul_right ..)
  exact (rank_horizontal_polynomial_companion F mon (fun _ : Unit ↦ F * X ^ 5)).trans
    ((congrArg (F.natDegree - ·) gd).trans (Nat.sub_self _))

end BarnettGCDTest
