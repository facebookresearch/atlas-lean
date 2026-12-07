/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.DerivedCoefficientNaturality
public import MathlibExt.Algebra.Homology.Hochschild.EnvelopingTensorChange

/-!
# The native left-derived coefficient transformation

For a fixed algebra, a bimodule map gives the existing balanced tensor
transformation on all left enveloping modules. Its native left derivation agrees
with the actual Hochschild coefficient map under the earned projective bar
comparisons. The coefficient carriers use a common height, and their flatness is
not required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.Algebra.Hochschild.AdjacentBar

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  {N : Type w} [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
  [SMulCommClass A Aᵐᵒᵖ N] [SMulCommClass k A N] [SMulCommClass k Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
  (f : M →ₗ[k] N) (hl : ∀ a m, f (a • m) = a • f m)
  (hr : ∀ (a : Aᵐᵒᵖ) m, f (a • m) = a • f m)

/-- Bimodule coefficient change is a natural transformation of the existing
balanced tensor functors. Scalar restriction by the identity is removed through
the native restriction identity and functor unitor. -/
def coefficientTensorTransformation :
    coefficientTensorFunctor k A M ⟶ coefficientTensorFunctor k A N := by
  letI := EnvelopingCoefficient.rightEnvelopingModule k A M
  letI := EnvelopingCoefficient.rightEnvelopingModule k A N
  let F := coefficientTensorFunctor k A M
  let e := EnvelopingAlgebra k A
  have hf : ∀ (a : e) (m : M),
      f (MulOpposite.op a • m) = MulOpposite.op a • f m := by
    intro a m
    exact EnvelopingCoefficient.rightEnvelopingAction_naturality k A M f hl hr a m
  exact (Functor.leftUnitor F).inv ≫
    (Functor.isoWhiskerRight (ModuleCat.restrictScalarsId e) F).inv ≫
      ModuleCat.BalancedTensor.Along.natTrans k (AlgHom.id k e) f hf

/-- The native coefficient transformation sends a pure balanced tensor
`[m ⊗ x]` to `[f(m) ⊗ x]`. -/
theorem coefficientTensorTransformation_mk
    (Q : ModuleCat.{max u v} (EnvelopingAlgebra k A)) (m : M) (x : Q) :
    letI := EnvelopingCoefficient.rightEnvelopingModule k A M
    letI := EnvelopingCoefficient.rightEnvelopingModule k A N
    letI : Module k Q := Module.compHom Q (algebraMap k (EnvelopingAlgebra k A))
    ((coefficientTensorTransformation k A M f hl hr).app Q).hom
        (TensorProduct.Balanced.mk k (EnvelopingAlgebra k A) M Q m x) =
      TensorProduct.Balanced.mk k (EnvelopingAlgebra k A) N Q (f m) x := by
  rfl

/-- Prolonging the native coefficient transformation to the actual enveloping
bar gives the existing coefficient tensor bar chain map. -/
theorem coefficientTensorTransformation_bar :
    (NatTrans.mapHomologicalComplex (coefficientTensorTransformation k A M f hl hr)
      (.down ℕ)).app (envelopingBar k A) = coefficientTensorComplexMap k A M f hl hr := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  letI := EnvelopingCoefficient.rightEnvelopingModule k A M
  letI := EnvelopingCoefficient.rightEnvelopingModule k A N
  letI : Module k (envelopingBarDegree k A n).carrier :=
    Module.compHom _ (algebraMap k (EnvelopingAlgebra k A))
  apply TensorProduct.Balanced.hom_ext
  intro m x
  rw [coefficientTensorTransformation_mk]
  exact (coefficientTensorLevelMap_mk k A M f hl hr n m x).symm

variable [Module.Projective k A]

/-- Native left derivation of the balanced coefficient transformation is the
derived coefficient base-change map for the identity algebra. The equality
uses the actual bar and its native projective-resolution comparison. -/
theorem derivedCoefficientBaseChange_eq_native_leftDerived (n : ℕ) :
    ((NatTrans.leftDerived (coefficientTensorTransformation k A M f hl hr) n).app
      (regularEnvelopingTarget k A)).hom =
      derivedCoefficientBaseChange k A M (AlgHom.id k A) f hl
        (fun a m => hr (MulOpposite.op a) m) n := by
  let P := envelopingBarProjectiveResolution k A
  let jM := coefficientTensorChainIso k A M
  let jN := coefficientTensorChainIso k A N
  let raw := ModuleCat.Algebra.Hochschild.mapInSameUniverse (NonUnitalAlgHom.id k A) f hl
    (fun a m => hr (MulOpposite.op a) m)
  have hraw : raw = originalCoefficientChainMap k A M f hl hr := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    rw [ModuleCat.Algebra.Hochschild.mapInSameUniverse_f] <;> rfl
  have hMiddle : jM.hom ≫ raw ≫ jN.inv = coefficientTensorComplexMap k A M f hl hr := by
    rw [hraw, ← coefficientTensorChainIso_hom_naturality k A M f hl hr]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hH := congrArg (fun a => HomologicalComplex.homologyMap a n) hMiddle
  simp only [HomologicalComplex.homologyMap_comp] at hH
  have hNative := ProjectiveResolution.leftDerived_app_eq
    (coefficientTensorTransformation k A M f hl hr) P n
  rw [coefficientTensorTransformation_bar] at hNative
  rw [hNative, derivedCoefficientBaseChange,
    ModuleCat.Algebra.Hochschild.rawHomologyLinearMap_eq_native]
  ext x
  change (P.isoLeftDerivedObj (coefficientTensorFunctor k A N) n).inv.hom
      ((HomologicalComplex.homologyMap (coefficientTensorComplexMap k A M f hl hr) n).hom
        ((P.isoLeftDerivedObj (coefficientTensorFunctor k A M) n).hom.hom x)) =
    (P.isoLeftDerivedObj (coefficientTensorFunctor k A N) n).inv.hom
      ((HomologicalComplex.homologyMap jN.inv n).hom
        ((HomologicalComplex.homologyMap raw n).hom
          ((HomologicalComplex.homologyMap jM.hom n).hom
            ((P.isoLeftDerivedObj (coefficientTensorFunctor k A M) n).hom.hom x))))
  exact congrArg (P.isoLeftDerivedObj (coefficientTensorFunctor k A N) n).inv.hom
    (ConcreteCategory.congr_hom hH
      ((P.isoLeftDerivedObj (coefficientTensorFunctor k A M) n).hom.hom x)).symm

end ModuleCat.Algebra.Hochschild.AdjacentBar
