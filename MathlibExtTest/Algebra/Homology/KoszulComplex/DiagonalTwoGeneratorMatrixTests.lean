/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.GeneratorMatrixMaps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# The genuine noninvertible mod-four diagonal generator matrix

The polynomial-module matrix is diag(2,1). It has the original nonzero kernel vector `2e₀`.
The target variable functional `g` and source functional `g.comp A` are defined from that
actual matrix, so native Koszul compatibility is structural. The original degree-two word
maps to twice itself and is nonzero; two exterior matrix applications kill it. The corresponding
whole-chain composition uses the actual intermediate functional, not an assumed endomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory KoszulComplex

namespace MathlibExtTest.KoszulComplex.DiagonalTwoGeneratorMatrix

private abbrev P := MvPolynomial (Fin 2) (ZMod 4)
private abbrev V := Fin 2 →₀ P

private def e (i : Fin 2) : V := Finsupp.single i 1

private def coefficient (i : Fin 2) : P := Fin.cases 2 (fun _ => 1) i

private def column (i : Fin 2) : V := coefficient i • e i

private def matrix : Module.End P V := Finsupp.linearCombination P column

private def targetFunctional : V →ₗ[P] P := finsuppFunctional P MvPolynomial.X

private def sourceFunctional : V →ₗ[P] P := targetFunctional.comp matrix

private def twiceSourceFunctional : V →ₗ[P] P := sourceFunctional.comp matrix

private def top : ⋀[P]^2 V := exteriorPower.ιMulti P 2 e

private def kernelVector : V := 2 • e 0

private def topReader : (⋀[P]^2 V) →ₗ[P] P :=
  (polynomialExteriorBasis (ZMod 4) 2).coord
    (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin 2)))

private theorem matrix_e (i : Fin 2) : matrix (e i) = coefficient i • e i := by
  rw [matrix, e, Finsupp.linearCombination_single]
  rw [one_smul]

private theorem four_zero : (4 : P) = 0 := by norm_num

private theorem top_image : exteriorPower.map 2 matrix top = 2 • top := by
  rw [top, exteriorPower.map_apply_ιMulti]
  have h : (fun i => matrix (e i)) = fun i => coefficient i • e i := by
    funext i
    exact matrix_e i
  rw [h, AlternatingMap.map_smul_univ]
  have hp : (∏ i : Fin 2, coefficient i) = (2 : P) := by
    simp [Fin.prod_univ_two, coefficient]
  rw [hp]

private theorem top_read : topReader top = (1 : P) := by
  change (polynomialExteriorBasis (ZMod 4) 2).repr top
    (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin 2))) = 1
  have htop : top = polynomialExteriorBasis (ZMod 4) 2
      (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.refl (Fin 2))) := by
    rw [top, polynomialExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      Equiv.symm_apply_apply]
    apply congrArg (exteriorPower.ιMulti P 2)
    funext i
    rw [Finsupp.coe_basisSingleOne]
    rfl
  rw [htop, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- The original kernel vector is nonzero before applying the matrix. -/
theorem original_kernel_nonzero : kernelVector ≠ 0 := by
  intro h
  have hv := congrArg (fun v : V => MvPolynomial.constantCoeff (v 0)) h
  change MvPolynomial.constantCoeff ((2 : P) * 1) = MvPolynomial.constantCoeff 0 at hv
  norm_num at hv

/-- The actual polynomial-module diagonal matrix kills its original nonzero kernel vector. -/
theorem actual_kernel_zero : matrix kernelVector = 0 := by
  rw [kernelVector, map_smul, matrix_e]
  change (2 : P) • ((2 : P) • e 0) = 0
  rw [smul_smul]
  have h : (2 : P) * 2 = 0 := by norm_num
  rw [h, zero_smul]

/-- The actual matrix is not injective. -/
theorem actual_matrix_not_injective : ¬ Function.Injective matrix := by
  intro h
  have hz : kernelVector = 0 := by
    apply h
    rw [actual_kernel_zero, map_zero]
  exact original_kernel_nonzero hz

/-- The source functional is exactly the structural composite with the target functional. -/
theorem structural_functional_compatibility : targetFunctional.comp matrix = sourceFunctional :=
  rfl

/-- The original degree-two word is mapped to twice itself by the actual exterior matrix. -/
theorem actual_exterior_top_image : exteriorPower.map 2 matrix top = 2 • top := top_image

/-- The actual degree-two image is nonzero over the mod-four polynomial ring. -/
theorem actual_exterior_top_nonzero : exteriorPower.map 2 matrix top ≠ 0 := by
  intro h
  have hr := congrArg topReader h
  rw [top_image, map_smul, top_read, map_zero] at hr
  have hv := congrArg MvPolynomial.constantCoeff hr
  norm_num at hv

/-- Two actual exterior matrix applications kill the original top word. -/
theorem actual_exterior_twice_zero :
    exteriorPower.map 2 matrix (exteriorPower.map 2 matrix top) = 0 := by
  rw [top_image, map_smul, top_image, smul_smul]
  have h : (2 : P) * 2 = 0 := by norm_num
  rw [h, zero_smul]

/-- The actual native lifted Koszul map has the computed degree-two matrix image. -/
theorem actual_native_map_top :
    ((liftedGeneratorMap.{0, 0, 0, 0} P sourceFunctional targetFunctional matrix rfl).f 2).hom
        (ULift.up top) = ULift.up (2 • top) := by
  rw [liftedGeneratorMap_apply, ULift.down_up, top_image]

/-- The intermediate source functional is used by the actual native whole-chain composition. -/
theorem actual_native_composition :
    liftedGeneratorMap.{0, 0, 0, 0} P twiceSourceFunctional sourceFunctional matrix rfl ≫
        liftedGeneratorMap.{0, 0, 0, 0} P sourceFunctional targetFunctional matrix rfl =
      liftedGeneratorMap.{0, 0, 0, 0} P twiceSourceFunctional targetFunctional (matrix.comp matrix)
        (by rw [← LinearMap.comp_assoc]; rfl) :=
  liftedGeneratorMap_comp P twiceSourceFunctional sourceFunctional targetFunctional
    matrix matrix rfl rfl

/-- The actual composite degree-two component has zero value on the original word. -/
theorem actual_native_composition_top_zero :
    ((liftedGeneratorMap.{0, 0, 0, 0} P twiceSourceFunctional targetFunctional (matrix.comp matrix)
      (by rw [← LinearMap.comp_assoc]; rfl)).f 2).hom (ULift.up top) = 0 := by
  rw [liftedGeneratorMap_apply, ULift.down_up, exteriorPower.map_comp]
  change ULift.up (exteriorPower.map 2 matrix (exteriorPower.map 2 matrix top)) = 0
  rw [actual_exterior_twice_zero]

end MathlibExtTest.KoszulComplex.DiagonalTwoGeneratorMatrix
