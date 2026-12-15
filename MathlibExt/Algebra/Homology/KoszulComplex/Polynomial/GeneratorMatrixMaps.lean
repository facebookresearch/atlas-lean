/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.GeneratorPresentationMaps
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite-column generator matrices and arbitrary polynomial coefficient maps

A column `A i : J →₀ S[I]` is the actual image of the original variable generator `e_i`.
Native `Finsupp.linearCombination` gives the generator map. For a target functional with
values `b_j`, the structural condition is `Σ_j A_{ji} b_j = X_i`. It earns the functional
compatibility needed by the existing Koszul map; no chain-square or isomorphism is an input.

The exterior map is the existing coefficient map followed by the native exterior power of
this linear combination. Matrix composition uses the actual finite-column product. All
indices and coefficient heights remain independent, and the matrices need not be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace KoszulComplex

universe u v w t h

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S]
variable {I : Type v} [LinearOrder I] {J : Type t}

local notation "Pᴿ" => MvPolynomial I R
local notation "Pˢ" => MvPolynomial I S
local notation "Vᴿ" => I →₀ Pᴿ
local notation "Vˢ" => I →₀ Pˢ
local notation "N" => J →₀ Pˢ
local notation "xˢ" => finsuppFunctional Pˢ (MvPolynomial.X : I → Pˢ)

/-- The original coefficient and finite-column matrix map, in its native semilinear type. -/
def polynomialGeneratorMatrixExteriorMap (f : R →+* S) (A : I → N) (n : ℕ) :
    (⋀[Pᴿ]^n Vᴿ) →ₛₗ[MvPolynomial.map f] (⋀[Pˢ]^n N) :=
  { toFun := fun z => exteriorPower.map n (Finsupp.linearCombination Pˢ A)
      (polynomialExteriorBaseMap f n z)
    map_add' := by
      intro z q
      rw [map_add, map_add]
    map_smul' := by
      intro p z
      rw [polynomialExteriorBaseMap_smul, map_smul] }

/-- The matrix exterior value retains the two actual existing maps. -/
@[simp]
theorem polynomialGeneratorMatrixExteriorMap_apply (f : R →+* S) (A : I → N) (n : ℕ)
    (z : ⋀[Pᴿ]^n Vᴿ) :
    polynomialGeneratorMatrixExteriorMap f A n z =
      exteriorPower.map n (Finsupp.linearCombination Pˢ A) (polynomialExteriorBaseMap f n z) := rfl

/-- The finite-column matrix condition earns the actual functional compatibility equation. -/
theorem polynomialGeneratorMatrix_functional (A : I → N) (b : J → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i) :
    (finsuppFunctional Pˢ b).comp (Finsupp.linearCombination Pˢ A) = xˢ := by
  change (Finsupp.linearCombination Pˢ b).comp (Finsupp.linearCombination Pˢ A) =
    Finsupp.linearCombination Pˢ (MvPolynomial.X : I → Pˢ)
  rw [← Finsupp.linearCombination_linear_comp]
  apply congrArg (Finsupp.linearCombination Pˢ)
  funext i
  exact hA i

/-- A compatible finite-column matrix gives the original native polynomial presentation map. -/
def polynomialGeneratorMatrixMap (f : R →+* S) (A : I → N) (b : J → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i) :=
  polynomialPresentationMap.{u, v, w, max v w t, h} (I := I) f (finsuppFunctional Pˢ b)
    (Finsupp.linearCombination Pˢ A) (polynomialGeneratorMatrix_functional A b hA)

/-- Every original finite exterior word is mapped to the wedge of the actual matrix columns. -/
theorem polynomialGeneratorMatrixMap_basis (f : R →+* S) (A : I → N) (b : J → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i) (n : ℕ)
    (s : Set.powersetCard I n) :
    ((polynomialGeneratorMatrixMap f A b hA).f n).hom
        (ULift.up (polynomialExteriorBasis R n s)) =
      ULift.up (exteriorPower.ιMulti Pˢ n
        (fun j => A (Set.powersetCard.ofFinEmbEquiv.symm s j))) := by
  have hs := polynomialPresentationMap_basis_ιMulti f (finsuppFunctional Pˢ b)
    (Finsupp.linearCombination Pˢ A) (polynomialGeneratorMatrix_functional A b hA) n s
  simpa only [polynomialGeneratorMatrixMap, Finsupp.linearCombination_single, one_smul] using hs

/-- Original polynomial coefficients are carried through the actual finite-column wedge. -/
theorem polynomialGeneratorMatrixExteriorMap_smul_basis (f : R →+* S) (A : I → N) (n : ℕ)
    (p : Pᴿ) (s : Set.powersetCard I n) :
    polynomialGeneratorMatrixExteriorMap f A n (p • polynomialExteriorBasis R n s) =
      MvPolynomial.map f p • exteriorPower.ιMulti Pˢ n
        (fun j => A (Set.powersetCard.ofFinEmbEquiv.symm s j)) := by
  rw [polynomialGeneratorMatrixExteriorMap_apply, polynomialExteriorBaseMap_smul_basis,
    map_smul, polynomialExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti]
  apply congrArg (fun z => MvPolynomial.map f p • exteriorPower.ιMulti Pˢ n z)
  funext j
  rw [Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, one_smul]

/-- Structural matrix compatibility gives the original signed differential square. -/
theorem polynomialGeneratorMatrixExteriorMap_differential (f : R →+* S) (A : I → N)
    (b : J → Pˢ) (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i)
    (n : ℕ) (z : ⋀[Pᴿ]^(n + 1) Vᴿ) :
    differential Pˢ N (finsuppFunctional Pˢ b) n
        (polynomialGeneratorMatrixExteriorMap f A (n + 1) z) =
      polynomialGeneratorMatrixExteriorMap f A n
        (differential Pᴿ Vᴿ (finsuppFunctional Pᴿ MvPolynomial.X) n z) := by
  change differential Pˢ N (finsuppFunctional Pˢ b) n
    (exteriorPower.map (n + 1) (Finsupp.linearCombination Pˢ A)
      (polynomialExteriorBaseMap f (n + 1) z)) = _
  have hd := LinearMap.congr_fun (differential_naturality Pˢ Vˢ xˢ
    (finsuppFunctional Pˢ b) (Finsupp.linearCombination Pˢ A)
      (polynomialGeneratorMatrix_functional A b hA) n)
        (polynomialExteriorBaseMap f (n + 1) z)
  rw [← polynomialExteriorBaseMap_differential] at hd
  exact hd

/-- The native degree-zero augmentation retains the original mapped polynomial scalar. -/
theorem polynomialGeneratorMatrixExteriorMap_augmentation (f : R →+* S) (A : I → N)
    (b : J → Pˢ) (z : ⋀[Pᴿ]^0 Vᴿ) :
    augmentationLinear Pˢ N (finsuppFunctional Pˢ b)
        (polynomialGeneratorMatrixExteriorMap f A 0 z) =
      Ideal.Quotient.mk (ideal Pˢ N (finsuppFunctional Pˢ b))
        (MvPolynomial.map f (exteriorPower.zeroEquiv Pᴿ Vᴿ z)) := by
  rw [augmentationLinear_apply]
  have ha := LinearMap.congr_fun
    (exteriorPower.zeroEquiv_naturality (Finsupp.linearCombination Pˢ A))
      (polynomialExteriorBaseMap f 0 z)
  change Ideal.Quotient.mk _ (exteriorPower.zeroEquiv Pˢ N
    (exteriorPower.map 0 (Finsupp.linearCombination Pˢ A)
      (polynomialExteriorBaseMap f 0 z))) = _
  rw [ha, polynomialExteriorBaseMap_zeroEquiv]

/-- Compatible matrix generators contain the actual polynomial variable augmentation ideal. -/
theorem polynomialGeneratorMatrix_ideal_le (A : I → N) (b : J → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i) :
    ideal Pˢ Vˢ xˢ ≤ ideal Pˢ N (finsuppFunctional Pˢ b) :=
  ideal_le_of_compatible Pˢ xˢ (finsuppFunctional Pˢ b)
    (Finsupp.linearCombination Pˢ A) (polynomialGeneratorMatrix_functional A b hA)

/-- The actual matrix augmentation retains the original constant-coefficient image. -/
theorem polynomialGeneratorMatrixExteriorMap_augmentation_constant (f : R →+* S)
    (A : I → N) (b : J → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i) (z : ⋀[Pᴿ]^0 Vᴿ) :
    augmentationLinear Pˢ N (finsuppFunctional Pˢ b)
        (polynomialGeneratorMatrixExteriorMap f A 0 z) =
      Ideal.Quotient.mk (ideal Pˢ N (finsuppFunctional Pˢ b))
        (MvPolynomial.C (f (MvPolynomial.constantCoeff (exteriorPower.zeroEquiv Pᴿ Vᴿ z)))) := by
  rw [polynomialGeneratorMatrixExteriorMap_augmentation]
  apply Ideal.Quotient.eq.mpr
  apply polynomialGeneratorMatrix_ideal_le A b hA
  rw [polynomialIdeal_eq_kerConstantCoeff (I := I) S]
  change MvPolynomial.constantCoeff (MvPolynomial.map f
    (exteriorPower.zeroEquiv Pᴿ Vᴿ z) - MvPolynomial.C
      (f (MvPolynomial.constantCoeff (exteriorPower.zeroEquiv Pᴿ Vᴿ z)))) = 0
  rw [map_sub, MvPolynomial.constantCoeff_map, MvPolynomial.constantCoeff_C, sub_self]

universe z

variable {L : Type z}

/-- Native finite-column multiplication is the actual composite linear generator map. -/
theorem polynomialGeneratorMatrix_linear_comp (A : I → J →₀ Pˢ) (B : J → L →₀ Pˢ) :
    (Finsupp.linearCombination Pˢ B).comp (Finsupp.linearCombination Pˢ A) =
      Finsupp.linearCombination Pˢ (fun i => Finsupp.linearCombination Pˢ B (A i)) :=
  (Finsupp.linearCombination_linear_comp Pˢ (Finsupp.linearCombination Pˢ B)).symm

/-- Actual exterior matrix maps compose using the same original finite-column product. -/
theorem polynomialGeneratorMatrixExteriorMap_comp (f : R →+* S) (A : I → J →₀ Pˢ)
    (B : J → L →₀ Pˢ) (n : ℕ) (z : ⋀[Pᴿ]^n Vᴿ) :
    exteriorPower.map n (Finsupp.linearCombination Pˢ B)
        (polynomialGeneratorMatrixExteriorMap f A n z) =
      polynomialGeneratorMatrixExteriorMap f
        (fun i => Finsupp.linearCombination Pˢ B (A i)) n z := by
  rw [polynomialGeneratorMatrixExteriorMap_apply, polynomialGeneratorMatrixExteriorMap_apply]
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, polynomialGeneratorMatrix_linear_comp]

/-- Structural functional equations compose through the actual finite-column product. -/
theorem polynomialGeneratorMatrix_functional_comp (A : I → J →₀ Pˢ)
    (B : J → L →₀ Pˢ) (b : J → Pˢ) (c : L → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i)
    (hB : ∀ j, finsuppFunctional Pˢ c (B j) = b j) :
    ∀ i, finsuppFunctional Pˢ c (Finsupp.linearCombination Pˢ B (A i)) = MvPolynomial.X i := by
  have hb : (finsuppFunctional Pˢ c).comp (Finsupp.linearCombination Pˢ B) =
      finsuppFunctional Pˢ b := by
    change (Finsupp.linearCombination Pˢ c).comp (Finsupp.linearCombination Pˢ B) =
      Finsupp.linearCombination Pˢ b
    rw [← Finsupp.linearCombination_linear_comp]
    apply congrArg (Finsupp.linearCombination Pˢ)
    funext j
    exact hB j
  intro i
  exact (LinearMap.congr_fun hb (A i)).trans (hA i)

/-- Actual whole matrix presentation maps compose with the subsequent compatible generator map. -/
theorem polynomialGeneratorMatrixMap_comp (f : R →+* S) (A : I → J →₀ Pˢ)
    (B : J → L →₀ Pˢ) (b : J → Pˢ) (c : L → Pˢ)
    (hA : ∀ i, finsuppFunctional Pˢ b (A i) = MvPolynomial.X i)
    (hB : ∀ j, finsuppFunctional Pˢ c (B j) = b j) :
    polynomialGeneratorMatrixMap.{u, v, w, t, max z h} f A b hA ≫
        ((ModuleCat.restrictScalars.{max u v w t z h} (MvPolynomial.map f)).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
          (liftedGeneratorMap.{max v w, max v w t, max v w z, max u h} Pˢ
            (finsuppFunctional Pˢ b) (finsuppFunctional Pˢ c)
              (Finsupp.linearCombination Pˢ B) (by
                change (Finsupp.linearCombination Pˢ c).comp (Finsupp.linearCombination Pˢ B) =
                  Finsupp.linearCombination Pˢ b
                rw [← Finsupp.linearCombination_linear_comp]
                apply congrArg (Finsupp.linearCombination Pˢ)
                funext j
                exact hB j)) =
      polynomialGeneratorMatrixMap.{u, v, w, z, max t h} f
        (fun i => Finsupp.linearCombination Pˢ B (A i)) c
          (polynomialGeneratorMatrix_functional_comp A B b c hA hB) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro p
  change ULift.up (exteriorPower.map n (Finsupp.linearCombination Pˢ B)
      (exteriorPower.map n (Finsupp.linearCombination Pˢ A)
        (polynomialExteriorBaseMap f n p.down))) =
    ULift.up (exteriorPower.map n
      (Finsupp.linearCombination Pˢ (fun i => Finsupp.linearCombination Pˢ B (A i)))
        (polynomialExteriorBaseMap f n p.down))
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, polynomialGeneratorMatrix_linear_comp]

/-- The original matrix identity uses the native free-module identity map. -/
theorem polynomialGeneratorMatrix_linear_id :
    Finsupp.linearCombination Pˢ (fun i : I => Finsupp.single i (1 : Pˢ)) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i p
  simp only [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one,
    LinearMap.id_apply]

/-- Identity columns recover the exact published exterior coefficient map. -/
theorem polynomialGeneratorMatrixExteriorMap_id (f : R →+* S) (n : ℕ) :
    polynomialGeneratorMatrixExteriorMap (I := I) f (fun i => Finsupp.single i (1 : Pˢ)) n =
      { polynomialExteriorBaseMap f n with
        map_smul' := fun p z => polynomialExteriorBaseMap_smul f n p z } := by
  apply LinearMap.ext; intro z
  change exteriorPower.map n (Finsupp.linearCombination Pˢ
    (fun i : I => Finsupp.single i (1 : Pˢ))) (polynomialExteriorBaseMap f n z) = _
  rw [polynomialGeneratorMatrix_linear_id, exteriorPower.map_id]

end KoszulComplex
