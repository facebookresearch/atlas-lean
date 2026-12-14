/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementLeftExt
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtPresentation

/-!
# Actual principal left Ext maps and their orientation

On the original left regular carrier, the differential is `x ↦ x*a`.
The first and second components `x ↦ x*r` and `x ↦ x*s` therefore give
the actual square `r*b=a*s`. The quotient map goes from `R/Ra` to `R/Rb`,
while Ext pulls back from the latter to the former. Its positive original
coefficient reader is `m ↦ r • m`.

The left coefficient action is additive and its cokernel is in abelian
groups. Native linear coefficient maps commute with the original class.
Successive left presentation parameters compose as `(r*t,s*u)` and
Ext acts in reverse order. No centrality is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MulOpposite

namespace ModuleCat.RegularElement

universe u v w t

variable (R : Type u) [Ring R] (M : ModuleCat.{max u v} R)

/-- The actual left regular Hom map retains an original linear coefficient map. -/
theorem leftRegularHomFrom_postcomp (m : M) {M' : ModuleCat.{max u v} R} (g : M ⟶ M') :
    leftRegularHomFrom.{u, v} R M m ≫ g = leftRegularHomFrom.{u, v} R M' (g.hom m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change g.hom (x.down.unop.unop • m) = x.down.unop.unop • g.hom m
  exact g.hom.map_smul _ _

/-- Precomposition by the left regular degree-one component acts on coefficients by `r`. -/
theorem leftDifferential_comp_leftRegularHomFrom (r : R) (m : M) :
    leftDifferential.{u, v} R r ≫ leftRegularHomFrom.{u, v} R M m =
      leftRegularHomFrom.{u, v} R M (r • m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x.down.unop.unop * r) • m = x.down.unop.unop • (r • m)
  exact mul_smul _ _ _

/-- Native Ext acts covariantly on the original left coefficient. -/
abbrev leftQuotientExtOneCoefficientMap (a : R) {M' : ModuleCat.{max u v} R} (g : M ⟶ M') :
    AddCommGrpCat.of (Ext.{max u v} (leftQuotient.{u, v} R a) M 1) ⟶
      AddCommGrpCat.of (Ext.{max u v} (leftQuotient.{u, v} R a) M' 1) :=
  (extFunctorObj (leftQuotient.{u, v} R a) 1).map g

/-- The native left coefficient map preserves the original positive connecting class. -/
theorem leftQuotientExtOneClass_coefficient (a : R) (ha : IsRightRegular a) (m : M)
    {M' : ModuleCat.{max u v} R} (g : M ⟶ M') :
    leftQuotientExtOneCoefficientMap R M a g (leftQuotientExtOneClass R M a ha m) =
      leftQuotientExtOneClass R M' a ha (g.hom m) := by
  change ((leftSequence_shortExact R a ha).extClass.comp
      (Ext.mk₀ (leftRegularHomFrom R M m)) (add_zero 1)).comp (Ext.mk₀ g) (add_zero 1) = _
  rw [ShortComplex.ShortExact.extClass_comp_mk₀_postcomp, leftRegularHomFrom_postcomp]
  rfl

/-- The actual additive left-action cokernel map of a linear coefficient. -/
def coefficientLeftCokernelMap (a : R) {M' : ModuleCat.{max u v} R} (g : M ⟶ M') :
    coefficientLeftCokernel R M a ⟶ coefficientLeftCokernel R M' a :=
  cokernel.map _ _
    ((forget₂ (ModuleCat R) AddCommGrpCat).map g)
    ((forget₂ (ModuleCat R) AddCommGrpCat).map g) (by
      apply AddCommGrpCat.ext
      intro m
      exact g.hom.map_smul a m)

/-- The left-action cokernel retains the original coefficient representative. -/
@[reassoc (attr := simp)]
theorem coefficientLeftCokernelMap_π (a : R) {M' : ModuleCat.{max u v} R} (g : M ⟶ M') :
    cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)) ≫
        coefficientLeftCokernelMap R M a g =
      (forget₂ (ModuleCat R) AddCommGrpCat).map g ≫
        cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M')) :=
  cokernel.π_desc _ _ _

/-- The actual left Ext reader is natural in arbitrary original linear coefficients. -/
@[reassoc]
theorem leftQuotientExtOneIso_coefficient (a : R) (ha : IsRightRegular a)
    {M' : ModuleCat.{max u v} R} (g : M ⟶ M') :
    leftQuotientExtOneCoefficientMap R M a g ≫ (leftQuotientExtOneIso R M' a ha).hom =
      (leftQuotientExtOneIso R M a ha).hom ≫ coefficientLeftCokernelMap R M a g := by
  apply (cancel_epi (leftQuotientExtOneIso R M a ha).inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)))).1
  apply AddCommGrpCat.ext
  intro m
  change (leftQuotientExtOneIso R M' a ha).hom
      (leftQuotientExtOneCoefficientMap R M a g
        ((leftQuotientExtOneIso R M a ha).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)) m))) =
    coefficientLeftCokernelMap R M a g
      (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)) m)
  rw [leftQuotientExtOneIso_inv_mk, leftQuotientExtOneClass_coefficient,
    leftQuotientExtOneIso_class]
  exact (ConcreteCategory.congr_hom (coefficientLeftCokernelMap_π R M a g) m).symm

/-- The actual left-module square has scalar relation `r*b=a*s`. -/
theorem leftPresentation_square_iff (a b r s : R) :
    leftDifferential.{u, v} R r ≫ leftDifferential.{u, v} R b =
        leftDifferential.{u, v} R a ≫ leftDifferential.{u, v} R s ↔ r * b = a * s := by
  constructor
  · intro h
    have hh := ConcreteCategory.congr_hom h (ULift.up (1 : Rᵐᵒᵖᵐᵒᵖ))
    have hu := congrArg (fun x : leftRegular.{u, v} R => x.down.unop.unop) hh
    simpa only [ModuleCat.comp_apply, leftDifferential_apply, unop_one, one_mul] using hu
  · intro h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    apply MulOpposite.unop_injective
    apply MulOpposite.unop_injective
    change (x.down.unop.unop * r) * b = (x.down.unop.unop * a) * s
    rw [mul_assoc, h, ← mul_assoc]

/-- The same actual left square is the right square over the opposite ring. -/
theorem leftPresentation_op_condition (a b r s : R) (h : r * b = a * s) :
    op b * op r = op s * op a := by
  change op (r * b) = op (a * s)
  exact congrArg op h

/-- The native left quotient map is the exact ring-equivalence image of the original model map. -/
abbrev leftQuotientMap (a b r s : R) (h : r * b = a * s) :
    leftQuotient.{u, v} R a ⟶ leftQuotient.{u, v} R b :=
  (leftOppositeEquivalence.{u, v} R).functor.map
    (principalQuotientMap.{u, v} Rᵐᵒᵖ (op a) (op b) (op r) (op s)
      (leftPresentation_op_condition R a b r s h).symm)

/-- The actual native left short-complex presentation morphism. -/
abbrev leftPresentationMorphism (a b r s : R) (h : r * b = a * s) :
    leftSequence.{u, v} R a ⟶ leftSequence.{u, v} R b :=
  ((leftOppositeEquivalence.{u, v} R).functor.mapShortComplex).map
    (principalPresentationMorphism.{u, v} Rᵐᵒᵖ (op a) (op b) (op r) (op s)
      (leftPresentation_op_condition R a b r s h).symm)

/-- Native first Ext pulls back along the actual principal left quotient map. -/
abbrev leftQuotientExtOnePullback (a b r s : R) (h : r * b = a * s) :
    AddCommGrpCat.of (Ext.{max u v} (leftQuotient.{u, v} R b) M 1) ⟶
      AddCommGrpCat.of (Ext.{max u v} (leftQuotient.{u, v} R a) M 1) :=
  ((extFunctor 1).map (leftQuotientMap.{u, v} R a b r s h).op).app M

/-- The actual contravariant left Ext map has positive coefficient reader `r • m`. -/
theorem leftQuotientExtOnePullback_class (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b) (m : M) :
    leftQuotientExtOnePullback R M a b r s h (leftQuotientExtOneClass R M b hb m) =
      leftQuotientExtOneClass R M a ha (r • m) := by
  let φ := leftPresentationMorphism.{u, v} R a b r s h
  change (Ext.mk₀ φ.τ₃).comp ((leftSequence_shortExact R b hb).extClass.comp
    (Ext.mk₀ (leftRegularHomFrom R M m)) (add_zero 1)) (zero_add 1) = _
  rw [ShortComplex.ShortExact.extClass_comp_mk₀_naturality
    (leftSequence_shortExact R b hb) (leftSequence_shortExact R a ha) φ]
  change (leftSequence_shortExact R a ha).extClass.comp
    (Ext.mk₀ (leftDifferential.{u, v} R r ≫ leftRegularHomFrom R M m)) (add_zero 1) = _
  rw [leftDifferential_comp_leftRegularHomFrom]
  rfl

/-- The native positive left connecting arrows retain the actual degree-one component. -/
@[reassoc]
theorem leftQuotientExtOnePullback_connecting (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b) :
    ((leftSequence_shortExact R b hb).extPresentationSequence M).g ≫
        leftQuotientExtOnePullback R M a b r s h =
      ((extFunctor 0).map (leftDifferential.{u, v} R r).op).app M ≫
        ((leftSequence_shortExact R a ha).extPresentationSequence M).g := by
  let φ := leftPresentationMorphism.{u, v} R a b r s h
  let m := (leftSequence_shortExact R b hb).extPresentationMap
    (leftSequence_shortExact R a ha) φ (𝟙 M)
  simpa only [m, ShortComplex.ShortExact.extPresentationMap, Functor.map_id, comp_id]
    using m.comm₂₃.symm

/-- The native additive cokernel map follows `r*(b*m)=a*(s*m)`. -/
def coefficientLeftPresentationMap (a b r s : R) (h : r * b = a * s) :
    coefficientLeftCokernel R M b ⟶ coefficientLeftCokernel R M a :=
  cokernel.map _ _ (AddCommGrpCat.ofHom (coefficientAction R s M))
    (AddCommGrpCat.ofHom (coefficientAction R r M)) (by
      apply AddCommGrpCat.ext
      intro m
      change r • (b • m) = a • (s • m)
      rw [← mul_smul, ← mul_smul, h])

/-- The actual left cokernel map retains the degree-one coefficient action by `r`. -/
@[reassoc (attr := simp)]
theorem coefficientLeftPresentationMap_π (a b r s : R) (h : r * b = a * s) :
    cokernel.π (AddCommGrpCat.ofHom (coefficientAction R b M)) ≫
        coefficientLeftPresentationMap R M a b r s h =
      AddCommGrpCat.ofHom (coefficientAction R r M) ≫
        cokernel.π (AddCommGrpCat.ofHom (coefficientAction R a M)) :=
  cokernel.π_desc _ _ _

/-- The earned left Ext isomorphisms compute the actual contravariant presentation map. -/
@[reassoc]
theorem leftQuotientExtOnePullback_cokernel (a b r s : R) (h : r * b = a * s)
    (ha : IsRightRegular a) (hb : IsRightRegular b) :
    leftQuotientExtOnePullback R M a b r s h ≫ (leftQuotientExtOneIso R M a ha).hom =
      (leftQuotientExtOneIso R M b hb).hom ≫ coefficientLeftPresentationMap R M a b r s h := by
  apply (cancel_epi (leftQuotientExtOneIso R M b hb).inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply (cancel_epi (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R b M)))).1
  apply AddCommGrpCat.ext
  intro m
  change (leftQuotientExtOneIso R M a ha).hom
      (leftQuotientExtOnePullback R M a b r s h
        ((leftQuotientExtOneIso R M b hb).inv
          (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R b M)) m))) =
    coefficientLeftPresentationMap R M a b r s h
      (cokernel.π (AddCommGrpCat.ofHom (coefficientAction R b M)) m)
  rw [leftQuotientExtOneIso_inv_mk,
    leftQuotientExtOnePullback_class R M a b r s h ha hb, leftQuotientExtOneIso_class]
  exact (ConcreteCategory.congr_hom (coefficientLeftPresentationMap_π R M a b r s h) m).symm

/-- Linear coefficients commute with actual principal left quotient pullback. -/
@[reassoc]
theorem leftQuotientExtOnePullback_coefficient (a b r s : R) (h : r * b = a * s)
    {M' : ModuleCat.{max u v} R} (g : M ⟶ M') :
    leftQuotientExtOneCoefficientMap R M b g ≫ leftQuotientExtOnePullback R M' a b r s h =
      leftQuotientExtOnePullback R M a b r s h ≫ leftQuotientExtOneCoefficientMap R M a g :=
  ((extFunctor 1).map (leftQuotientMap.{u, v} R a b r s h).op).naturality g

/-- Actual left presentation parameters compose as `(r*t,s*u)`. -/
theorem leftPresentation_comp_condition (a b c r s t u : R)
    (h : r * b = a * s) (h' : t * c = b * u) : (r * t) * c = a * (s * u) := by
  calc
    _ = r * (t * c) := mul_assoc _ _ _
    _ = r * (b * u) := by rw [h']
    _ = (r * b) * u := (mul_assoc _ _ _).symm
    _ = (a * s) * u := by rw [h]
    _ = _ := mul_assoc _ _ _

/-- The native exact quotient images preserve the correctly ordered left composition. -/
@[reassoc]
theorem leftQuotientMap_comp (a b c r s t u : R)
    (h : r * b = a * s) (h' : t * c = b * u) :
    leftQuotientMap.{u, v} R a b r s h ≫ leftQuotientMap.{u, v} R b c t u h' =
      leftQuotientMap.{u, v} R a c (r * t) (s * u)
        (leftPresentation_comp_condition R a b c r s t u h h') := by
  simp only [leftQuotientMap, ← Functor.map_comp, principalQuotientMap_comp, op_mul]

/-- Contravariance reverses successive left quotient maps and keeps `(r*t,s*u)`. -/
@[reassoc]
theorem leftQuotientExtOnePullback_comp (a b c r s t u : R)
    (h : r * b = a * s) (h' : t * c = b * u) :
    leftQuotientExtOnePullback R M b c t u h' ≫ leftQuotientExtOnePullback R M a b r s h =
      leftQuotientExtOnePullback R M a c (r * t) (s * u)
        (leftPresentation_comp_condition R a b c r s t u h h') := by
  simp only [leftQuotientExtOnePullback, ← NatTrans.comp_app, ← Functor.map_comp,
    ← op_comp, leftQuotientMap_comp]

end ModuleCat.RegularElement
