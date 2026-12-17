/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtCoefficients
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Regular.Opposite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The actual regular principal left-module Ext computation

The native double-opposite ring equivalence carries the existing regular
right presentation over the opposite ring to a left `R`-module presentation.
Its differential has original coordinate `x ↦ x*a`, so a right-regular `a`
gives the principal left quotient `R/Ra`.

Native exact-functor Ext transport and its coefficient counit identify
the existing right computation with the actual left-module Ext group.
The cokernel is the additive quotient by `m ↦ a • m`. The class is the
positive original connecting class, with its original coefficient map.
Category, ring and original coefficient universes remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R]

/-- The native ring-equivalence restriction identifies double-opposite modules with left modules. -/
abbrev leftOppositeEquivalence : ModuleCat.{max u v} Rᵐᵒᵖᵐᵒᵖ ≌ ModuleCat.{max u v} R :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.opOp R)

/-- The original left coefficient, regarded through the inverse native ring equivalence. -/
abbrev leftCoefficientModel (M : ModuleCat.{max u v} R) :
    ModuleCat.{max u v} Rᵐᵒᵖᵐᵒᵖ := (leftOppositeEquivalence.{u, v} R).inverse.obj M

/-- The existing opposite-ring regular carrier is an actual native left `R`-module. -/
abbrev leftRegular : ModuleCat.{max u v} R :=
  (leftOppositeEquivalence.{u, v} R).functor.obj (rightRegular.{u, v} Rᵐᵒᵖ)

/-- Transport the original regular differential, rather than constructing another resolution. -/
abbrev leftDifferential (a : R) : leftRegular.{u, v} R ⟶ leftRegular.{u, v} R :=
  (leftOppositeEquivalence.{u, v} R).functor.map (leftMultiplication.{u, v} Rᵐᵒᵖ (op a))

/-- The left-module differential is right multiplication in the original ring coordinate. -/
theorem leftDifferential_apply (a : R) (x : leftRegular.{u, v} R) :
    ((leftDifferential.{u, v} R a).hom x).down.unop.unop = x.down.unop.unop * a := rfl

/-- The actual principal left quotient is the native image of the opposite-ring quotient. -/
abbrev leftQuotient (a : R) : ModuleCat.{max u v} R :=
  (leftOppositeEquivalence.{u, v} R).functor.obj (quotient.{u, v} Rᵐᵒᵖ (op a))

/-- Exact ring-equivalence restriction identifies this object with the native left cokernel. -/
def leftQuotientCokernelIso (a : R) :
    leftQuotient.{u, v} R a ≅ cokernel (leftDifferential.{u, v} R a) :=
  PreservesCokernel.iso (leftOppositeEquivalence.{u, v} R).functor
    (leftMultiplication.{u, v} Rᵐᵒᵖ (op a))

/-- The actual principal left ideal inside the native regular left carrier. -/
abbrev leftPrincipalIdeal (a : R) : Submodule R (leftRegular.{u, v} R) :=
  (leftDifferential.{u, v} R a).hom.range

/-- Its original coordinate is precisely an element `r*a` of the principal left ideal. -/
theorem mem_leftPrincipalIdeal_iff (a : R) (x : leftRegular.{u, v} R) :
    x ∈ leftPrincipalIdeal.{u, v} R a ↔ ∃ r : R, r * a = x.down.unop.unop := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.down.unop.unop,
      congrArg (fun z : leftRegular.{u, v} R => z.down.unop.unop) hy⟩
  · rintro ⟨r, hr⟩
    refine ⟨ULift.up (op (op r)), ?_⟩
    apply ULift.ext
    apply MulOpposite.unop_injective
    apply MulOpposite.unop_injective
    exact hr

/-- The categorical left quotient is the native quotient by the actual principal left ideal. -/
def leftQuotientIsoRange (a : R) :
    leftQuotient.{u, v} R a ≅
      ModuleCat.of R (leftRegular.{u, v} R ⧸ leftPrincipalIdeal.{u, v} R a) :=
  leftQuotientCokernelIso.{u, v} R a ≪≫
    ModuleCat.cokernelIsoRangeQuotient (leftDifferential.{u, v} R a)

/-- The original left presentation is obtained by the native exact ring-equivalence functor. -/
abbrev leftSequence (a : R) : ShortComplex (ModuleCat.{max u v} R) :=
  (sequence.{u, v} Rᵐᵒᵖ (op a)).map (leftOppositeEquivalence.{u, v} R).functor

/-- Right regularity gives the actual short exact principal left presentation. -/
theorem leftSequence_shortExact (a : R) (ha : IsRightRegular a) :
    (leftSequence.{u, v} R a).ShortExact :=
  (sequence_shortExact.{u, v} Rᵐᵒᵖ (op a) (isLeftRegular_op.2 ha)).map_of_exact
    (leftOppositeEquivalence.{u, v} R).functor

/-- The transported existing projective model has the same actual left differential. -/
theorem leftProjectiveModel_d_one_zero (a : R) (ha : IsRightRegular a) :
    ((((leftOppositeEquivalence.{u, v} R).functor).mapHomologicalComplex (.down ℕ)).obj
      (projectiveResolution.{u, v} Rᵐᵒᵖ (op a) (isLeftRegular_op.2 ha)).complex).d 1 0 =
        leftDifferential.{u, v} R a := by
  change (leftOppositeEquivalence.{u, v} R).functor.map
    ((projectiveResolution.{u, v} Rᵐᵒᵖ (op a) (isLeftRegular_op.2 ha)).complex.d 1 0) = _
  rw [projectiveResolution_d_one_zero]
  rfl

variable (M : ModuleCat.{max u v} R)

/-- The scalar-action additive cokernel for an arbitrary original left coefficient. -/
abbrev coefficientLeftCokernel (a : R) : AddCommGrpCat.{max u v} :=
  cokernel (AddCommGrpCat.ofHom (coefficientAction R a M))

/-- The existing opposite-ring coefficient cokernel is the original left-action cokernel. -/
def leftCoefficientModelCokernelIso (a : R) :
    coefficientRightCokernel Rᵐᵒᵖ (op a) (leftCoefficientModel.{u, v} R M) ≅
      coefficientLeftCokernel.{u, v} R M a := Iso.refl _

/-- The regular original left coefficient map uses the native exact functor and its counit. -/
def leftRegularHomFrom (m : M) : leftRegular.{u, v} R ⟶ M :=
  (leftOppositeEquivalence.{u, v} R).functor.map
      (regularHomFrom.{u, v} Rᵐᵒᵖ (leftCoefficientModel.{u, v} R M) m) ≫
    ((leftOppositeEquivalence.{u, v} R).counitIso.app M).hom

/-- The original left regular Hom map has coordinate `x • m`. -/
theorem leftRegularHomFrom_apply (m : M) (x : leftRegular.{u, v} R) :
    (leftRegularHomFrom.{u, v} R M m).hom x = x.down.unop.unop • m := rfl

/-- The actual positive connecting class for the original principal left presentation. -/
def leftQuotientExtOneClass (a : R) (ha : IsRightRegular a) (m : M) :
    Ext.{max u v} (leftQuotient.{u, v} R a) M 1 :=
  (leftSequence_shortExact.{u, v} R a ha).extClass.comp
    (Ext.mk₀ (leftRegularHomFrom.{u, v} R M m)) (add_zero 1)

/-- Native exact-functor Ext transport followed by its native coefficient counit. -/
def leftExtTransport (a : R) :
    AddCommGrpCat.of (Ext.{max u v} (quotient.{u, v} Rᵐᵒᵖ (op a))
      (leftCoefficientModel.{u, v} R M) 1) ⟶
        AddCommGrpCat.of (Ext.{max u v} (leftQuotient.{u, v} R a) M 1) :=
  AddCommGrpCat.ofHom ((leftOppositeEquivalence.{u, v} R).functor.mapExtAddHom
      (quotient.{u, v} Rᵐᵒᵖ (op a)) (leftCoefficientModel.{u, v} R M) 1) ≫
    (extFunctorObj (leftQuotient.{u, v} R a) 1).map
      ((leftOppositeEquivalence.{u, v} R).counitIso.app M).hom

/-- This native equivalence transport earns its Ext isomorphism in the original universes. -/
instance leftExtTransport_isIso (a : R) : IsIso (leftExtTransport.{u, v} R M a) := by
  let F := (leftOppositeEquivalence.{u, v} R).functor
  let b := AddCommGrpCat.ofHom (F.mapExtAddHom
    (quotient.{u, v} Rᵐᵒᵖ (op a)) (leftCoefficientModel.{u, v} R M) 1)
  have hb := F.mapExt_bijective_of_preservesProjectiveObjects
    (quotient.{u, v} Rᵐᵒᵖ (op a)) (leftCoefficientModel.{u, v} R M) 1
  haveI : Mono b := (AddCommGrpCat.mono_iff_injective b).2 hb.injective
  haveI : Epi b := (AddCommGrpCat.epi_iff_surjective b).2 hb.surjective
  haveI : IsIso b := isIso_of_mono_of_epi b
  let E := (extFunctorObj (leftQuotient.{u, v} R a) 1).mapIso
    ((leftOppositeEquivalence.{u, v} R).counitIso.app M)
  change IsIso (b ≫ E.hom)
  exact (asIso b ≪≫ E).isIso_hom

/-- The transport retains the actual positive original left connecting class. -/
theorem leftExtTransport_class (a : R) (ha : IsRightRegular a) (m : M) :
    leftExtTransport.{u, v} R M a
        (quotientExtOneClass.{u, v} Rᵐᵒᵖ (leftCoefficientModel.{u, v} R M)
          (op a) (isLeftRegular_op.2 ha) m) =
      leftQuotientExtOneClass.{u, v} R M a ha m := by
  change (((sequence_shortExact.{u, v} Rᵐᵒᵖ (op a) (isLeftRegular_op.2 ha)).extClass.comp
      (Ext.mk₀ (regularHomFrom.{u, v} Rᵐᵒᵖ (leftCoefficientModel.{u, v} R M) m))
        (add_zero 1)).mapExactFunctor (leftOppositeEquivalence.{u, v} R).functor).comp
    (Ext.mk₀ ((leftOppositeEquivalence.{u, v} R).counitIso.app M).hom) (add_zero 1) = _
  erw [ShortComplex.ShortExact.extClass_comp_mk₀_mapExactFunctor_postcomp]
  rfl

/-- The actual left Ext group has its earned scalar-action cokernel identification. -/
def leftQuotientExtOneIso (a : R) (ha : IsRightRegular a) :
    AddCommGrpCat.of (Ext.{max u v} (leftQuotient.{u, v} R a) M 1) ≅
      coefficientLeftCokernel.{u, v} R M a :=
  (asIso (leftExtTransport.{u, v} R M a)).symm ≪≫
    quotientExtOneIso.{u, v} Rᵐᵒᵖ (leftCoefficientModel.{u, v} R M)
      (op a) (isLeftRegular_op.2 ha) ≪≫ leftCoefficientModelCokernelIso.{u, v} R M a

/-- The actual left connecting class reads as its original coefficient cokernel representative. -/
theorem leftQuotientExtOneIso_class (a : R) (ha : IsRightRegular a) (m : M) :
    (leftQuotientExtOneIso.{u, v} R M a ha).hom
      (leftQuotientExtOneClass.{u, v} R M a ha m) =
        cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)) m := by
  let E := asIso (leftExtTransport.{u, v} R M a)
  have hm : E.inv (leftQuotientExtOneClass.{u, v} R M a ha m) =
      quotientExtOneClass.{u, v} Rᵐᵒᵖ (leftCoefficientModel.{u, v} R M)
        (op a) (isLeftRegular_op.2 ha) m := by
    rw [← leftExtTransport_class R M a ha m]
    exact ConcreteCategory.congr_hom E.hom_inv_id _
  change (leftCoefficientModelCokernelIso.{u, v} R M a).hom
    ((quotientExtOneIso.{u, v} Rᵐᵒᵖ (leftCoefficientModel.{u, v} R M)
      (op a) (isLeftRegular_op.2 ha)).hom
        (E.inv (leftQuotientExtOneClass.{u, v} R M a ha m))) = _
  erw [hm, quotientExtOneIso_class]
  rfl

/-- The inverse comparison represents exactly the original positive left connecting class. -/
theorem leftQuotientExtOneIso_inv_mk (a : R) (ha : IsRightRegular a) (m : M) :
    (leftQuotientExtOneIso.{u, v} R M a ha).inv
        (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)) m) =
      leftQuotientExtOneClass.{u, v} R M a ha m := by
  rw [← leftQuotientExtOneIso_class R M a ha m]
  exact ConcreteCategory.congr_hom (leftQuotientExtOneIso.{u, v} R M a ha).hom_inv_id _

/-- Original left coefficients may retain an independent height before their native lift. -/
abbrev leftQuotientExtOneIsoAt (a : R) (ha : IsRightRegular a) (N : ModuleCat.{w} R) :
    let L := ModuleCat.uliftFunctor.{max u w t, w} R
    AddCommGrpCat.of (Ext.{max u w t} (leftQuotient.{u, max w t} R a) (L.obj N) 1) ≅
      coefficientLeftCokernel.{u, max w t} R (L.obj N) a :=
  leftQuotientExtOneIso.{u, max w t} R
    ((ModuleCat.uliftFunctor.{max u w t, w} R).obj N) a ha

end ModuleCat.RegularElement
