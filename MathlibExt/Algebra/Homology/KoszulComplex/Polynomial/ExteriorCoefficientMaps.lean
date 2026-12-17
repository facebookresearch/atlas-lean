/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.CoefficientMaps

/-!
# Coefficient maps on the original polynomial Koszul exterior powers

The original ordered exterior basis transports the actual coefficient-ring map back to the
original exterior-power terms. Its coordinate formula is proved from the native basis maps.
The signed differential and the given polynomial augmentation commute with this transport.
The statements retain the original exterior elements and the independent coefficient heights.

This file does not replace the original Koszul complex or its resolution. It supplies the
additive and integer-linear component maps between the original terms over two coefficient
rings, with their identity, composition, scalar and augmentation laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace KoszulComplex

universe u v w t

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S]
variable {T : Type t} [CommRing T] {I : Type v} [LinearOrder I]

local notation:max "P" A:max => MvPolynomial I A
local notation:max "V" A:max => I →₀ P A
local notation:max "K" A:max n:max => ⋀[P A]^n (V A)

/-- Transport the actual coefficient map through the original ordered exterior coordinates. -/
def polynomialExteriorBaseMap (f : R →+* S) (n : ℕ) : K R n →+ K S n :=
  (polynomialExteriorBasis S n).repr.symm.toAddMonoidHom.comp
    ((polynomialCoefficientBaseMap f n).comp
      (polynomialExteriorBasis R n).repr.toAddMonoidHom)

/-- The native chart of the original mapped exterior element is the actual coefficient image. -/
@[simp]
theorem polynomialExteriorBaseMap_repr (f : R →+* S) (n : ℕ) (z : K R n) :
    (polynomialExteriorBasis S n).repr (polynomialExteriorBaseMap f n z) =
      polynomialCoefficientBaseMap f n ((polynomialExteriorBasis R n).repr z) := by
  change (polynomialExteriorBasis S n).repr ((polynomialExteriorBasis S n).repr.symm
    (polynomialCoefficientBaseMap f n ((polynomialExteriorBasis R n).repr z))) = _
  exact (polynomialExteriorBasis S n).repr.apply_symm_apply _

/-- An original basis coefficient retains the same exterior index after coefficient change. -/
theorem polynomialExteriorBaseMap_smul_basis (f : R →+* S) (n : ℕ) (p : P R)
    (s : Set.powersetCard I n) :
    polynomialExteriorBaseMap f n (p • polynomialExteriorBasis R n s) =
      MvPolynomial.map f p • polynomialExteriorBasis S n s := by
  classical
  apply (polynomialExteriorBasis S n).repr.injective
  rw [polynomialExteriorBaseMap_repr]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    polynomialCoefficientBaseMap_single]

/-- The coefficient map preserves the original exterior basis vector. -/
theorem polynomialExteriorBaseMap_basis (f : R →+* S) (n : ℕ)
    (s : Set.powersetCard I n) :
    polynomialExteriorBaseMap f n (polynomialExteriorBasis R n s) =
      polynomialExteriorBasis S n s := by
  simpa only [one_smul, map_one] using polynomialExteriorBaseMap_smul_basis f n 1 s

/-- Polynomial scalar endomorphisms are intertwined with their actual mapped scalars. -/
theorem polynomialExteriorBaseMap_smul (f : R →+* S) (n : ℕ) (p : P R) (z : K R n) :
    polynomialExteriorBaseMap f n (p • z) =
      MvPolynomial.map f p • polynomialExteriorBaseMap f n z := by
  apply (polynomialExteriorBasis S n).repr.injective
  rw [polynomialExteriorBaseMap_repr, map_smul,
    polynomialCoefficientBaseMap_polynomial_smul, map_smul, polynomialExteriorBaseMap_repr]

/-- The original exterior terms retain the coefficient identity. -/
theorem polynomialExteriorBaseMap_id (n : ℕ) :
    polynomialExteriorBaseMap (I := I) (RingHom.id R) n = AddMonoidHom.id (K R n) := by
  apply AddMonoidHom.ext
  intro z
  apply (polynomialExteriorBasis R n).repr.injective
  rw [polynomialExteriorBaseMap_repr, polynomialCoefficientBaseMap_id]
  rfl

/-- The actual maps between original exterior terms respect coefficient composition. -/
theorem polynomialExteriorBaseMap_comp (f : R →+* S) (g : S →+* T) (n : ℕ) :
    (polynomialExteriorBaseMap (I := I) g n).comp (polynomialExteriorBaseMap f n) =
      polynomialExteriorBaseMap (g.comp f) n := by
  apply AddMonoidHom.ext
  intro z
  apply (polynomialExteriorBasis T n).repr.injective
  simp only [AddMonoidHom.comp_apply, polynomialExteriorBaseMap_repr]
  exact congrArg (fun h => h ((polynomialExteriorBasis R n).repr z))
    (polynomialCoefficientBaseMap_comp f g n)

/-- Coefficient change commutes with the literal differential of the original Koszul complex. -/
theorem polynomialExteriorBaseMap_differential (f : R →+* S) (n : ℕ) (z : K R (n + 1)) :
    polynomialExteriorBaseMap f n
        (differential (P R) (V R) (finsuppFunctional (P R) MvPolynomial.X) n z) =
      differential (P S) (V S) (finsuppFunctional (P S) MvPolynomial.X) n
        (polynomialExteriorBaseMap f (n + 1) z) := by
  apply (polynomialExteriorBasis S n).repr.injective
  rw [polynomialExteriorBaseMap_repr, ← polynomialCoefficientDifferential_repr R n,
    ← polynomialCoefficientDifferential_repr S n, polynomialExteriorBaseMap_repr]
  exact polynomialCoefficientBaseMap_differential f n _

/-- The original homogeneous exterior projection commutes with coefficient change. -/
theorem polynomialExteriorBaseMap_homogeneousPart (f : R →+* S) (n d : ℕ) (z : K R n) :
    polynomialExteriorBaseMap f n (polynomialHomogeneousPart R n d z) =
      polynomialHomogeneousPart S n d (polynomialExteriorBaseMap f n z) := by
  apply (polynomialExteriorBasis S n).repr.injective
  rw [polynomialExteriorBaseMap_repr, ← polynomialCoefficientHomogeneousPart_repr R n d,
    ← polynomialCoefficientHomogeneousPart_repr S n d, polynomialExteriorBaseMap_repr]
  exact polynomialCoefficientBaseMap_homogeneousPart f n d _

/-- Homogeneous original exterior elements retain their coefficient degree. -/
theorem polynomialExteriorBaseMap_isHomogeneous (f : R →+* S) (n d : ℕ) (z : K R n)
    (hz : IsPolynomialHomogeneous R n d z) :
    IsPolynomialHomogeneous S n d (polynomialExteriorBaseMap f n z) := by
  intro s
  rw [polynomialExteriorBaseMap_repr]
  exact polynomialCoefficientBaseMap_isHomogeneous f n d _ hz s

/-- The scalar reader of every original degree-zero exterior basis vector is one. -/
theorem polynomialExteriorBasis_zeroEquiv (s : Set.powersetCard I 0) :
    exteriorPower.zeroEquiv (P R) (V R) (polynomialExteriorBasis R 0 s) = 1 := by
  rw [polynomialExteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  exact exteriorPower.zeroEquiv_ιMulti _

/-- The native zero-exterior-degree scalar reader is the sum of the original coordinates. -/
theorem polynomialExterior_zeroEquiv_eq_sum_repr (z : K R 0) :
    exteriorPower.zeroEquiv (P R) (V R) z =
      ((polynomialExteriorBasis R 0).repr z).sum (fun _ p => p) := by
  classical
  calc
    exteriorPower.zeroEquiv (P R) (V R) z = exteriorPower.zeroEquiv (P R) (V R)
        (Finsupp.linearCombination (P R) (polynomialExteriorBasis R 0)
          ((polynomialExteriorBasis R 0).repr z)) := by
      rw [Module.Basis.linearCombination_repr]
    _ = _ := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        polynomialExteriorBasis_zeroEquiv, smul_eq_mul, mul_one]

/-- The original scalar reader commutes with coefficient change in degree zero. -/
theorem polynomialExteriorBaseMap_zeroEquiv (f : R →+* S) (z : K R 0) :
    exteriorPower.zeroEquiv (P S) (V S) (polynomialExteriorBaseMap f 0 z) =
      MvPolynomial.map f (exteriorPower.zeroEquiv (P R) (V R) z) := by
  rw [polynomialExterior_zeroEquiv_eq_sum_repr, polynomialExteriorBaseMap_repr,
    polynomialExterior_zeroEquiv_eq_sum_repr]
  exact polynomialCoefficientBaseMap_sum f 0 _

/-- The given polynomial augmentations retain their original constant coefficient after mapping. -/
theorem polynomialAugmentation_baseMap (f : R →+* S) (z : K R 0) :
    ((polynomialAugmentation (I := I) S).f 0).hom (polynomialExteriorBaseMap f 0 z) =
      ULift.up (f (((polynomialAugmentation (I := I) R).f 0).hom z).down) := by
  rw [polynomialAugmentation_apply, polynomialAugmentation_apply,
    polynomialExteriorBaseMap_zeroEquiv]
  apply congrArg ULift.up
  exact MvPolynomial.coeff_map f _ 0

/-- An injective coefficient map is injective on the original exterior terms. -/
theorem polynomialExteriorBaseMap_injective (f : R →+* S) (hf : Function.Injective f)
    (n : ℕ) : Function.Injective (polynomialExteriorBaseMap (I := I) f n) := by
  intro z w h
  apply (polynomialExteriorBasis R n).repr.injective
  apply polynomialCoefficientBaseMap_injective f hf n
  have hr := congrArg (polynomialExteriorBasis S n).repr h
  simpa only [polynomialExteriorBaseMap_repr] using hr

/-- Native underlying module endomorphisms retain the original exterior composition law. -/
theorem polynomialExteriorBaseMap_intLinear_mul (f g : R →+* R) (n : ℕ) :
    (polynomialExteriorBaseMap (I := I) (f.comp g) n).toIntLinearMap =
      (polynomialExteriorBaseMap f n).toIntLinearMap *
        (polynomialExteriorBaseMap g n).toIntLinearMap := by
  apply LinearMap.ext
  intro z
  change polynomialExteriorBaseMap (f.comp g) n z =
    polynomialExteriorBaseMap f n (polynomialExteriorBaseMap g n z)
  exact (congrArg (fun h => h z) (polynomialExteriorBaseMap_comp g f n)).symm

/-- The actual original exterior differential intertwines native underlying module maps. -/
theorem polynomialExteriorBaseMap_intLinear_differential (f : R →+* S) (n : ℕ) :
    ((differential (P S) (V S)
      (finsuppFunctional (P S) MvPolynomial.X) n).toAddMonoidHom.toIntLinearMap).comp
        (polynomialExteriorBaseMap (I := I) f (n + 1)).toIntLinearMap =
      (polynomialExteriorBaseMap f n).toIntLinearMap.comp
        ((differential (P R) (V R)
          (finsuppFunctional (P R) MvPolynomial.X) n).toAddMonoidHom.toIntLinearMap) := by
  apply LinearMap.ext
  intro z
  exact (polynomialExteriorBaseMap_differential f n z).symm

end KoszulComplex
