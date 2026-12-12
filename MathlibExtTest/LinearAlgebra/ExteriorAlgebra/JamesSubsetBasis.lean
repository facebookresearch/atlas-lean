/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ExteriorAlgebra.JamesSubsetBasis
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.ZMod.Basic

/-! # Ordered subset products with signs, torsion and noninvertible commutation scalar -/

open AlgebraicTopology.JamesSubset

noncomputable section

namespace JamesSubsetTest

private abbrev V := Fin 4 → ℤ
private def b := Pi.basisFun ℤ (Fin 4)
private abbrev S : Finset (Fin 4) := Finset.univ
private abbrev v : List V := S.sort.map b
private abbrev E (k : ℕ) : ExteriorAlgebra ℤ V := subsetSum (v.map (ExteriorAlgebra.ι ℤ)) k

private lemma prodRule (i j : ℕ) : E i * E j = if Odd i ∧ Odd j then 0 else
    (i / 2 + j / 2).choose (i / 2) • E (i + j) := exterior_mul v i j

-- In rank four the coefficient of the top exterior monomial is 2, not 6 or 0.
-- Both odd factors below are nonzero, although their product vanishes.
example : b.ExteriorAlgebra.coord S (E 2 * E 2) = 2 ∧ E 1 ≠ 0 ∧ E 3 ≠ 0 ∧ E 1 * E 3 = 0 := by
  have hh (k : Fin (S.card + 1)) : E k ≠ 0 := by
    simpa only [E, v, List.map_map, Function.comp_def] using
      (linearIndependent_exterior b S).ne_zero k
  have htop : E 4 = b.ExteriorAlgebra S := by
    have h := subsetSum_exterior_basis b S S.card
    rw [Finset.powersetCard_self, Finset.sum_singleton] at h
    simpa only [E, v, List.map_map, Function.comp_def, S, Finset.card_univ, Fintype.card_fin]
      using h
  refine ⟨?_, hh ⟨1, by decide⟩, hh ⟨3, by decide⟩, ?_⟩
  · have h : E 2 * E 2 = (2 : ℕ) • E 4 := by
      simpa only [ite_eq_right (by decide : ¬(Odd 2 ∧ Odd 2)),
        show (2 / 2 + 2 / 2).choose (2 / 2) = 2 by decide] using prodRule 2 2
    rw [h, htop, map_nsmul]; simp [Module.Basis.coord_apply]
  · simpa only [ite_eq_left (by decide : Odd 1 ∧ Odd 3)] using prodRule 1 3

-- Over F₂ a factorial may vanish without annihilating the underlying subset class:
-- in F₂[x, y]/(x²,y²), (x+y)²=0 but xy≠0.
private abbrev K := ZMod 2
private abbrev P := MvPolynomial (Fin 2) K
private abbrev J : Ideal P := Ideal.span ({MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} : Set P)
private abbrev u (i : Fin 2) := Ideal.Quotient.mk J (MvPolynomial.X i)

example : (u 0 + u 1) ^ 2 = 0 ∧ subsetSum [u 0, u 1] 2 ≠ 0 := by
  let l := [u 0, u 1]
  have hu (i : Fin 2) : u i * u i = 0 := by
    change Ideal.Quotient.mk J _ * Ideal.Quotient.mk J _ = 0
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]; apply Ideal.subset_span
    fin_cases i <;> simp
  have leq : l.sum = u 0 + u 1 := by simp [l]
  have he : subsetSum l 2 = u 0 * u 1 := by simpa [l] using subsetSum_length l
  constructor
  · have hz : (2 : P ⧸ J) = 0 := (map_ofNat (algebraMap K (P ⧸ J)) 2).symm.trans
      ((congrArg (algebraMap K (P ⧸ J)) (by decide : (2 : K) = 0)).trans (map_zero _))
    rw [← leq, sum_pow l (by simp [l, hu]) (List.pairwise_of_forall_mem_list fun _ _ _ _ =>
      Commute.all ..), show Nat.factorial 2 = 2 by decide, nsmul_eq_mul]
    exact (congrArg (· * subsetSum l 2) hz).trans (zero_mul _)
  · change subsetSum l 2 ≠ 0; rw [he]; intro h
    have h' : MvPolynomial.X 0 * MvPolynomial.X 1 ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((map_mul (Ideal.Quotient.mk J) _ _).trans h)
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let T : Set (Fin 2 →₀ ℕ) := {Finsupp.single 0 2, Finsupp.single 1 2}
    have ht : (fun e => MvPolynomial.monomial e (1 : K)) '' T =
        {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2} := by simp [T, MvPolynomial.X_pow_eq_monomial]
    change _ ∈ Ideal.span _ at h'; rw [← ht] at h'
    have hd : d ∈ (MvPolynomial.X 0 * MvPolynomial.X 1 : P).support := by
      simp [d, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    obtain ⟨e, he', hle⟩ := MvPolynomial.mem_ideal_span_monomial_image.mp h' d hd
    rcases he' with rfl | he'
    · simpa [d] using (Finsupp.single_le_iff.mp hle)
    · obtain rfl : e = Finsupp.single 1 2 := he'; simpa [d] using (Finsupp.single_le_iff.mp hle)

-- The q relation is directional and q need not be invertible. For the matrix units
-- E₀₁,E₁₂ the reverse product vanishes, but the forward product is E₀₂.
private abbrev A := Matrix (Fin 3) (Fin 3) ℤ
private abbrev x : A := Matrix.single 0 1 1
private abbrev y : A := Matrix.single 1 2 1

example : (subsetSum [x, y] 1 * subsetSum [x, y] 1) 0 2 = 1 ∧ (subsetSum [y, x] 2) 0 2 = 0 := by
  have xx : x * x = 0 := Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have yy : y * y = 0 := Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have yx : y * x = 0 := Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
  have h := subsetSum_mul (0 : ℤ) [x, y] (by simp [xx, yy]) (by simp [yx]) 1 1
  have hxy : subsetSum [x, y] 2 = x * y := by simpa using subsetSum_length [x, y]
  have hyx : subsetSum [y, x] 2 = y * x := by simpa using subsetSum_length [y, x]
  rw [h, show MathlibExt.gaussBinom (0 : ℤ) (1 + 1) 1 = 1 by decide, one_smul, hxy, hyx, yx]
  simp [x, y, Matrix.single_apply_same]

end JamesSubsetTest
