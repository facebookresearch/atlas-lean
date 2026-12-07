/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.AdjacentBarResolutionComparison
public import MathlibExt.Algebra.Homology.Hochschild.CoefficientMapFunctoriality

/-!
# Naturality of the derived enveloping coefficient model

For a ground-projective algebra `A`, the enveloping bar resolution computes
`Lₙ(M ⊗[Aᵉ] -)(A)`. The existing bar comparison therefore transports the actual
Hochschild algebra/coefficient map to this derived model. The coefficient bimodule
is arbitrary; its flatness is not used. Both algebra and coefficient universes
remain independent.

The resulting maps commute with the earned Hochschild comparisons, identities,
composition and computation on any supplied projective enveloping resolution.
The projectivity assumption concerns the algebra over the ground ring, rather
than the coefficient module or the algebra homomorphism.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v v' v'' w w' w''

namespace ModuleCat.Algebra.Hochschild.AdjacentBar

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

/-- The degree-`n` left-derived balanced tensor of an arbitrary bimodule with the
regular enveloping module. Its definition has no coefficient flatness assumption. -/
abbrev derivedCoefficientObject (n : ℕ) : ModuleCat.{max u v w} k :=
  ((coefficientTensorFunctor k A M).leftDerived n).obj (regularEnvelopingTarget k A)

variable {B : Type v'} [Ring B] [Algebra k B]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N] [Module Bᵐᵒᵖ N]
  [SMulCommClass B Bᵐᵒᵖ N] [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]
  [Module.Projective k A] [Module.Projective k B]

/-- A unital algebra map and an equivariant bimodule map induce a ground-linear
map between the derived enveloping models. Both comparisons used here are earned
from the projective bar resolutions of the two ground-projective algebras. -/
def derivedCoefficientBaseChange (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
    (n : ℕ) : derivedCoefficientObject k A M n →ₗ[k] derivedCoefficientObject k B N n :=
  (coefficientHochschildHomologyIsoDerived k B N n).hom.hom.comp
    ((ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
      g.toNonUnitalAlgHom f hl hr n).comp
        (coefficientHochschildHomologyIsoDerived k A M n).inv.hom)

/-- Applying base change after the bar-derived comparison is the actual
Hochschild homology map followed by the target bar-derived comparison. -/
theorem derivedCoefficientBaseChange_hochschild (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
    (n : ℕ) (x : (ModuleCat.Algebra.Hochschild.chainComplex k A M).homology n) :
    derivedCoefficientBaseChange k A M g f hl hr n
        ((coefficientHochschildHomologyIsoDerived k A M n).hom.hom x) =
      (coefficientHochschildHomologyIsoDerived k B N n).hom.hom
        (ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
          g.toNonUnitalAlgHom f hl hr n x) := by
  let e := coefficientHochschildHomologyIsoDerived k A M n
  have hx : e.inv.hom (e.hom.hom x) = x := by
    exact e.toLinearEquiv.symm_apply_apply x
  change (coefficientHochschildHomologyIsoDerived k B N n).hom.hom
    (ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
      g.toNonUnitalAlgHom f hl hr n (e.inv.hom (e.hom.hom x))) = _
  rw [hx]

/-- The bar-derived comparisons form a commuting square of ground-linear maps
for every algebra/coefficient change. -/
theorem derivedCoefficientBaseChange_hochschild_square
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m) (n : ℕ) :
    (derivedCoefficientBaseChange k A M g f hl hr n).comp
        (coefficientHochschildHomologyIsoDerived k A M n).hom.hom =
      (coefficientHochschildHomologyIsoDerived k B N n).hom.hom.comp
        (ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
          g.toNonUnitalAlgHom f hl hr n) := by
  ext x
  exact derivedCoefficientBaseChange_hochschild k A M g f hl hr n x

/-- The inverse bar-derived comparisons carry the derived change map to the
actual Hochschild algebra/coefficient homology map. -/
theorem derivedCoefficientBaseChange_hochschild_inverse
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
    (n : ℕ) (x : derivedCoefficientObject k A M n) :
    (coefficientHochschildHomologyIsoDerived k B N n).inv.hom
        (derivedCoefficientBaseChange k A M g f hl hr n x) =
      ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
        g.toNonUnitalAlgHom f hl hr n
        ((coefficientHochschildHomologyIsoDerived k A M n).inv.hom x) := by
  exact (coefficientHochschildHomologyIsoDerived k B N n).toLinearEquiv.symm_apply_apply _

/-- Equivariance witnesses do not affect the derived coefficient map. -/
theorem derivedCoefficientBaseChange_witness_independent
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl hl' : ∀ a m, f (a • m) = g a • f m)
    (hr hr' : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m) (n : ℕ) :
    derivedCoefficientBaseChange k A M g f hl hr n =
      derivedCoefficientBaseChange k A M g f hl' hr' n := by
  congr

variable {k A M}

/-- The identity algebra and identity coefficient map act identically on the
derived enveloping coefficient object. -/
@[simp]
theorem derivedCoefficientBaseChange_id (n : ℕ) :
    derivedCoefficientBaseChange k A M (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M)
      (fun _ _ => rfl) (fun _ _ => rfl) n = LinearMap.id := by
  ext x
  change (coefficientHochschildHomologyIsoDerived k A M n).hom.hom
    (ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
      (NonUnitalAlgHom.id k A) (LinearMap.id : M →ₗ[k] M)
      (fun _ _ => rfl) (fun _ _ => rfl) n
      ((coefficientHochschildHomologyIsoDerived k A M n).inv.hom x)) = x
  rw [ModuleCat.Algebra.Hochschild.rawHomologyLinearMap_id]
  exact (coefficientHochschildHomologyIsoDerived k A M n).toLinearEquiv.apply_symm_apply x

variable {C : Type v''} [Ring C] [Algebra k C]
  {P : Type w''} [AddCommGroup P] [Module k P] [Module C P] [Module Cᵐᵒᵖ P]
  [SMulCommClass C Cᵐᵒᵖ P] [SMulCommClass k C P] [SMulCommClass k Cᵐᵒᵖ P]
  [IsScalarTower k C P] [IsScalarTower k Cᵐᵒᵖ P] [Module.Projective k C]

/-- Derived coefficient base change is functorial in simultaneous algebra and
coefficient changes. No flatness or injectivity of either coefficient map occurs. -/
theorem derivedCoefficientBaseChange_comp (g : A →ₐ[k] B) (h : B →ₐ[k] C)
    (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
    (hl' : ∀ b n, f' (b • n) = h b • f' n)
    (hr' : ∀ b n, f' (MulOpposite.op b • n) = MulOpposite.op (h b) • f' n) (n : ℕ) :
    (derivedCoefficientBaseChange k B N h f' hl' hr' n).comp
        (derivedCoefficientBaseChange k A M g f hl hr n) =
      derivedCoefficientBaseChange k A M (h.comp g) (f'.comp f)
        (fun a m => (congrArg f' (hl a m)).trans (hl' (g a) (f m)))
        (fun a m => (congrArg f' (hr a m)).trans (hr' (g a) (f m))) n := by
  ext x
  let eA := coefficientHochschildHomologyIsoDerived k A M n
  let eB := coefficientHochschildHomologyIsoDerived k B N n
  let eC := coefficientHochschildHomologyIsoDerived k C P n
  let a := ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
    g.toNonUnitalAlgHom f hl hr n
  let b := ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
    h.toNonUnitalAlgHom f' hl' hr' n
  change eC.hom.hom (b (eB.inv.hom (eB.hom.hom (a (eA.inv.hom x))))) = _
  rw [eB.toLinearEquiv.symm_apply_apply]
  have hcomp := ModuleCat.Algebra.Hochschild.rawHomologyLinearMap_comp
    g.toNonUnitalAlgHom h.toNonUnitalAlgHom f f' hl hr hl' hr' n
  exact congrArg eC.hom.hom (DFunLike.congr_fun hcomp (eA.inv.hom x))

end ModuleCat.Algebra.Hochschild.AdjacentBar

namespace ModuleCat.Algebra.Hochschild.AdjacentBar

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [Module.Projective k A]
  {B : Type v'} [Ring B] [Algebra k B]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N] [Module Bᵐᵒᵖ N]
  [SMulCommClass B Bᵐᵒᵖ N] [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N] [Module.Projective k B]

/-- On supplied projective enveloping resolutions, base change is computed by
the canonical comparisons to the actual Hochschild model. The supplied objects
are resolutions with their augmentations and projectivity proofs. -/
def coefficientResolutionBaseChange
    (PA : ProjectiveResolution (regularEnvelopingTarget k A))
    (PB : ProjectiveResolution (regularEnvelopingTarget k B))
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m) (n : ℕ) :
    (coefficientResolutionTensorComplex k A M PA).homology n →ₗ[k]
      (coefficientResolutionTensorComplex k B N PB).homology n :=
  (coefficientHochschildHomologyIsoForResolution k B N PB n).hom.hom.comp
    ((ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
      g.toNonUnitalAlgHom f hl hr n).comp
        (coefficientHochschildHomologyIsoForResolution k A M PA n).inv.hom)

/-- The native left-derived comparison to a supplied source resolution agrees
with the actual Hochschild comparison on every class. -/
theorem coefficientResolutionBaseChange_native_source
    (PA : ProjectiveResolution (regularEnvelopingTarget k A)) (n : ℕ)
    (x : (ModuleCat.Algebra.Hochschild.chainComplex k A M).homology n) :
    (PA.isoLeftDerivedObj (coefficientTensorFunctor k A M) n).hom.hom
        ((coefficientHochschildHomologyIsoDerived k A M n).hom.hom x) =
      (coefficientHochschildHomologyIsoForResolution k A M PA n).hom.hom x := by
  exact ConcreteCategory.congr_hom
    (coefficientHochschildHomologyIsoForResolution_derived k A M PA n) x

/-- Every pair of supplied projective enveloping resolutions computes the same
derived coefficient change, through the native left-derived comparisons. -/
theorem coefficientResolutionBaseChange_native_square
    (PA : ProjectiveResolution (regularEnvelopingTarget k A))
    (PB : ProjectiveResolution (regularEnvelopingTarget k B))
    (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
    (n : ℕ) (x : derivedCoefficientObject k A M n) :
    (PB.isoLeftDerivedObj (coefficientTensorFunctor k B N) n).hom.hom
        (derivedCoefficientBaseChange k A M g f hl hr n x) =
      coefficientResolutionBaseChange k A M PA PB g f hl hr n
        ((PA.isoLeftDerivedObj (coefficientTensorFunctor k A M) n).hom.hom x) := by
  let eA := coefficientHochschildHomologyIsoDerived k A M n
  let eB := coefficientHochschildHomologyIsoDerived k B N n
  let rA := coefficientHochschildHomologyIsoForResolution k A M PA n
  let rB := coefficientHochschildHomologyIsoForResolution k B N PB n
  let a := ModuleCat.Algebra.Hochschild.rawHomologyLinearMap
    g.toNonUnitalAlgHom f hl hr n
  have hs := coefficientResolutionBaseChange_native_source k A M PA n (eA.inv.hom x)
  have ht := coefficientResolutionBaseChange_native_source k B N PB n (a (eA.inv.hom x))
  have hcancel : eA.hom.hom (eA.inv.hom x) = x := eA.toLinearEquiv.apply_symm_apply x
  rw [hcancel] at hs
  change (PB.isoLeftDerivedObj (coefficientTensorFunctor k B N) n).hom.hom
      (eB.hom.hom (a (eA.inv.hom x))) =
    rB.hom.hom (a (rA.inv.hom
      ((PA.isoLeftDerivedObj (coefficientTensorFunctor k A M) n).hom.hom x)))
  rw [hs, rA.toLinearEquiv.symm_apply_apply]
  exact ht

/-- A nonzero Hochschild class remains nonzero in its earned derived enveloping
model. This includes classes with torsion, nonflat coefficients. -/
theorem derivedCoefficientClass_ne_zero
    (n : ℕ) (x : (ModuleCat.Algebra.Hochschild.chainComplex k A M).homology n)
    (hx : x ≠ 0) : (coefficientHochschildHomologyIsoDerived k A M n).hom.hom x ≠ 0 := by
  exact fun h => hx ((coefficientHochschildHomologyIsoDerived k A M n).toLinearEquiv.injective
    (h.trans (map_zero _).symm))

end ModuleCat.Algebra.Hochschild.AdjacentBar
