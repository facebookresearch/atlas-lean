/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.BoundaryTwo
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricAlgebraChangeMaps
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricBalancedConvolutionBoundary
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Tactic.Abel

/-!
# Derivation functionals on degree-one Hochschild chains

Let k be a commutative ring, A a commutative k-algebra and M a compatible A-module.
An A-valued k-derivation δ evaluates a degree-one chain by
m ⊗ a ↦ δ(a) · m. The Leibniz rule makes this functional vanish on degree-two
Hochschild boundaries. It factors through normalization because δ kills k · 1.

Every degree-one normalized chain is a cycle for symmetric coefficients. A nonzero
derivation value therefore detects a cycle which is not a boundary, without a
flatness, characteristic-zero or rational-coefficient hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped TensorProduct

universe u v v' w w'

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

private def coefficientLinearActionPair {V : Type v'} [AddCommGroup V] [Module k V]
    (d : V →ₗ[k] A) : M →ₗ[k] V →ₗ[k] M where
  toFun m :=
    { toFun := fun a => d a • m
      map_add' a b := by rw [map_add, add_smul]
      map_smul' r a := by rw [map_smul, smul_assoc] }
  map_add' m m' := by
    ext a
    exact smul_add (d a) m m'
  map_smul' r m := by
    ext a
    exact smul_comm (d a) r m

/-- A derivation kills the unit submodule k · 1, so it has a canonical linear map on
the quotient carrier of normalized Hochschild chains. -/
def quotientDerivation (δ : Derivation k A A) :
    ModuleCat.Algebra.Hochschild.quotientCarrier k A →ₗ[k] A :=
  (ModuleCat.Algebra.Hochschild.unitSubmodule k A).liftQ δ.toLinearMap (by
    apply Submodule.span_le.mpr
    rintro a (ha : a ∈ ({1} : Set A))
    obtain rfl := Set.mem_singleton_iff.mp ha
    change δ 1 = 0
    exact δ.map_one_eq_zero)

/-- The quotient derivation evaluates a representative by the original derivation. -/
@[simp]
theorem quotientDerivation_mkQ (δ : Derivation k A A) (a : A) :
    quotientDerivation k A δ
        ((ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ a) = δ a := rfl

/-- The degree-one derivation functional on the actual raw coefficient tensor module. -/
def degreeOneDerivation (δ : Derivation k A A) :
    M ⊗[k] TensorPower k 1 A →ₗ[k] M :=
  (TensorProduct.lift (coefficientLinearActionPair k A M δ.toLinearMap)).comp
    (ModuleCat.Algebra.Hochschild.oneEquiv k A M).toLinearMap

/-- The degree-one derivation functional has the formula δ(a₀) · m on a tensor word. -/
theorem degreeOneDerivation_tprod (δ : Derivation k A A) (m : M) (a : Fin 1 → A) :
    degreeOneDerivation k A M δ (m ⊗ₜ[k] PiTensorProduct.tprod k a) = δ (a 0) • m := by
  rw [degreeOneDerivation, LinearMap.comp_apply,
    ModuleCat.Algebra.Hochschild.oneEquiv_tprod, TensorProduct.lift.tmul]
  rfl

/-- The normalized degree-one functional uses the induced derivation on A/(k · 1). -/
def normalizedDegreeOneDerivation (δ : Derivation k A A) :
    M ⊗[k] TensorPower k 1 (ModuleCat.Algebra.Hochschild.quotientCarrier k A) →ₗ[k] M :=
  (TensorProduct.lift (coefficientLinearActionPair k A M (quotientDerivation k A δ))).comp
    (ModuleCat.Algebra.Hochschild.oneEquiv k
      (ModuleCat.Algebra.Hochschild.quotientCarrier k A) M).toLinearMap

/-- On a normalized representative, the derivation functional still evaluates δ(a₀) · m. -/
theorem normalizedDegreeOneDerivation_tprod (δ : Derivation k A A)
    (m : M) (a : Fin 1 → A) :
    normalizedDegreeOneDerivation k A M δ
        (m ⊗ₜ[k] PiTensorProduct.tprod k
          (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i))) =
      δ (a 0) • m := by
  rw [normalizedDegreeOneDerivation, LinearMap.comp_apply,
    ModuleCat.Algebra.Hochschild.oneEquiv_tprod, TensorProduct.lift.tmul]
  exact congrArg (fun a => a • m) (quotientDerivation_mkQ k A δ (a 0))

/-- The normalized functional composed with factorwise normalization is the raw
derivation functional as a ground-linear map. -/
theorem normalizedDegreeOneDerivation_normalization (δ : Derivation k A A) :
    (normalizedDegreeOneDerivation k A M δ).comp
        ((algebraNormalizationLevelMap k A M 1).restrictScalars k) =
      degreeOneDerivation k A M δ := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  change normalizedDegreeOneDerivation k A M δ
      ((ModuleCat.Algebra.Hochschild.normalizationLevelMap k A M 1).hom
        (m ⊗ₜ[k] PiTensorProduct.tprod k a)) =
    degreeOneDerivation k A M δ (m ⊗ₜ[k] PiTensorProduct.tprod k a)
  rw [ModuleCat.Algebra.Hochschild.normalizationLevelMap_tmul_tprod,
    normalizedDegreeOneDerivation_tprod, degreeOneDerivation_tprod]

/-- Evaluation by a normalized derivation after normalization agrees with raw evaluation
on every chain, including sums of tensor words. -/
theorem normalizedDegreeOneDerivation_normalization_apply (δ : Derivation k A A)
    (x : M ⊗[k] TensorPower k 1 A) :
    normalizedDegreeOneDerivation k A M δ (algebraNormalizationLevelMap k A M 1 x) =
      degreeOneDerivation k A M δ x :=
  DFunLike.congr_fun (normalizedDegreeOneDerivation_normalization k A M δ) x

/-- The Leibniz rule annihilates the complete degree-two Hochschild boundary. Both
coefficient endpoints participate in the cancellation. -/
theorem degreeOneDerivation_boundary (δ : Derivation k A A) :
    (degreeOneDerivation k A M δ).comp ((algebraBoundary k A M 1).restrictScalars k) = 0 := by
  letI : Module Aᵐᵒᵖ M := Module.oppositeOfCommutingAction A M
  letI : SMulCommClass A Aᵐᵒᵖ M := Module.oppositeOfCommutingAction_actionsComm A M
  letI : SMulCommClass k Aᵐᵒᵖ M :=
    Module.oppositeOfCommutingAction_smulComm A M (R := k)
  letI : IsScalarTower k Aᵐᵒᵖ M :=
    Module.oppositeOfCommutingAction_isScalarTower A M (R := k)
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  change degreeOneDerivation k A M δ
    (((ModuleCat.Algebra.Hochschild.chainComplex k A M).d 2 1).hom
      (m ⊗ₜ[k] PiTensorProduct.tprod k a)) = 0
  rw [ModuleCat.Algebra.Hochschild.chainComplex_d,
    ModuleCat.Algebra.Hochschild.boundary_two_tprod]
  simp only [map_add, map_sub, degreeOneDerivation_tprod]
  change δ (a 1) • (a 0 • m) - δ (a 0 * a 1) • m + δ (a 0) • (a 1 • m) = 0
  rw [δ.leibniz]
  simp only [smul_eq_mul, add_smul, smul_smul]
  rw [mul_comm (δ (a 1)) (a 0), mul_comm (δ (a 0)) (a 1)]
  abel

/-- A raw degree-two boundary has zero derivation value. -/
theorem degreeOneDerivation_boundary_apply (δ : Derivation k A A)
    (x : M ⊗[k] TensorPower k 2 A) :
    degreeOneDerivation k A M δ (algebraBoundary k A M 1 x) = 0 :=
  DFunLike.congr_fun (degreeOneDerivation_boundary k A M δ) x

/-- The normalized derivation functional also annihilates the descended boundary.
Surjectivity of normalization reduces the claim to the raw Leibniz cancellation. -/
theorem normalizedDegreeOneDerivation_boundary (δ : Derivation k A A) :
    (normalizedDegreeOneDerivation k A M δ).comp
        ((algebraNormalizedBoundary k A M 1).restrictScalars k) = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := algebraNormalizationLevelMap_surjective k A M 2 y
  change normalizedDegreeOneDerivation k A M δ
      (algebraNormalizedBoundary k A M 1 (algebraNormalizationLevelMap k A M 2 x)) = 0
  have hb : algebraNormalizedBoundary k A M 1 (algebraNormalizationLevelMap k A M 2 x) =
      algebraNormalizationLevelMap k A M 1 (algebraBoundary k A M 1 x) :=
    nativeNormalizationBoundary_apply k A M 1 x
  rw [hb, normalizedDegreeOneDerivation_normalization_apply]
  exact degreeOneDerivation_boundary_apply k A M δ x

/-- A normalized degree-two boundary has zero derivation value. -/
theorem normalizedDegreeOneDerivation_boundary_apply (δ : Derivation k A A)
    (x : M ⊗[k] TensorPower k 2 (ModuleCat.Algebra.Hochschild.quotientCarrier k A)) :
    normalizedDegreeOneDerivation k A M δ (algebraNormalizedBoundary k A M 1 x) = 0 :=
  DFunLike.congr_fun (normalizedDegreeOneDerivation_boundary k A M δ) x

/-- The normalized boundary from degree one to degree zero is zero for symmetric
coefficients, over an arbitrary commutative ground ring. -/
@[simp]
theorem algebraNormalizedBoundary_zero : algebraNormalizedBoundary k A M 0 = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := algebraNormalizationLevelMap_surjective k A M 1 y
  have h : algebraNormalizedBoundary k A M 0 (algebraNormalizationLevelMap k A M 1 x) =
      algebraNormalizationLevelMap k A M 0 (algebraBoundary k A M 0 x) :=
    nativeNormalizationBoundary_apply k A M 0 x
  simpa only [algebraBoundary_zero, LinearMap.zero_apply, map_zero] using h

/-- A nonzero derivation value detects a raw degree-one chain outside the range of b₂. -/
theorem degreeOneDerivation_not_boundary (δ : Derivation k A A)
    (x : M ⊗[k] TensorPower k 1 A) (hx : degreeOneDerivation k A M δ x ≠ 0) :
    x ∉ LinearMap.range (algebraBoundary k A M 1) := by
  rintro ⟨y, hy⟩
  apply hx
  rw [← hy]
  exact degreeOneDerivation_boundary_apply k A M δ y

/-- A nonzero normalized derivation value detects a normalized degree-one cycle which
is not a boundary. No flatness hypothesis on M over k is needed. -/
theorem normalizedDegreeOneDerivation_not_boundary (δ : Derivation k A A)
    (x : M ⊗[k] TensorPower k 1 (ModuleCat.Algebra.Hochschild.quotientCarrier k A))
    (hx : normalizedDegreeOneDerivation k A M δ x ≠ 0) :
    x ∉ LinearMap.range (algebraNormalizedBoundary k A M 1) := by
  rintro ⟨y, hy⟩
  apply hx
  rw [← hy]
  exact normalizedDegreeOneDerivation_boundary_apply k A M δ y

section AlgebraChange

variable {B : Type v'} [CommRing B] [Algebra k B]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]

/-- Compatible derivations and a semilinear coefficient map give a commuting evaluation
square on raw degree-one chains. The derivation condition is δ_B g = g δ_A. -/
theorem degreeOneDerivation_algebraChange (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) (δA : Derivation k A A) (δB : Derivation k B B)
    (hδ : ∀ a, δB (g a) = g (δA a)) (x : M ⊗[k] TensorPower k 1 A) :
    degreeOneDerivation k B N δB (algebraRawChangeLevel g f 1 x) =
      f (degreeOneDerivation k A M δA x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m a =>
    obtain ⟨a, rfl⟩ := (PiTensorProduct.subsingletonEquiv
      (R := k) (s := fun _ : Fin 1 => A) (0 : Fin 1)).symm.surjective a
    rw [PiTensorProduct.subsingletonEquiv_symm_apply']
    rw [algebraRawChangeLevel_tprod, degreeOneDerivation_tprod, degreeOneDerivation_tprod,
      hδ, f.map_smulₛₗ]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Compatible derivation evaluation is also natural after factorwise normalization. -/
theorem normalizedDegreeOneDerivation_algebraChange (g : A →ₐ[k] B)
    (f : M →ₛₗ[g.toRingHom] N) (δA : Derivation k A A) (δB : Derivation k B B)
    (hδ : ∀ a, δB (g a) = g (δA a))
    (y : M ⊗[k] TensorPower k 1 (ModuleCat.Algebra.Hochschild.quotientCarrier k A)) :
    normalizedDegreeOneDerivation k B N δB (algebraNormalizedChangeLevel g f 1 y) =
      f (normalizedDegreeOneDerivation k A M δA y) := by
  obtain ⟨x, rfl⟩ := algebraNormalizationLevelMap_surjective k A M 1 y
  rw [algebraNormalizedChangeLevel_normalization,
    normalizedDegreeOneDerivation_normalization_apply,
    normalizedDegreeOneDerivation_normalization_apply]
  exact degreeOneDerivation_algebraChange k A M g f δA δB hδ x

end AlgebraChange

end ModuleCat.Algebra.Hochschild.Symmetric
