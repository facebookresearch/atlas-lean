/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleComposition

/-!
# Three original module rings and native localized reassociation

For the actual projective coefficient localizers, both parenthesizations of
three bounded tensor functors preserve the stated quasi-isomorphisms. The
native source associator lifts to an actual natural isomorphism of their
localized functors. No supplied associator or expected-isomorphism is assumed.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u

namespace CochainComplex.Bounded

variable {R S T U : Type u} [Ring R] [Ring S] [Ring T] [Ring U]
    (E F H : Type u) [AddCommGroup E] [AddCommGroup F] [AddCommGroup H]
    [Module S E] [Module Rᵐᵒᵖ E] [SMulCommClass S Rᵐᵒᵖ E]
    [Module.Finite S E] [Module.Projective Rᵐᵒᵖ E]
    [Module T F] [Module Sᵐᵒᵖ F] [SMulCommClass T Sᵐᵒᵖ F]
    [Module.Finite T F] [Module.Projective Sᵐᵒᵖ F]
    [Module U H] [Module Tᵐᵒᵖ H] [SMulCommClass U Tᵐᵒᵖ H]
    [Module.Finite U H] [Module.Projective Tᵐᵒᵖ H]

/-- **The left-parenthesized original tensor localizers compose.**

The actual localizer $(T_E;T_F);T_H$ changes modules from `R` through `S,T`
to `U`, retaining the original bounded functors and coefficient order.

Source: derived here. -/
abbrev projectiveBimoduleTripleLeftLocalizer :
    LocalizerMorphism (fgModuleQuasiIsomorphisms R) (fgModuleQuasiIsomorphisms U) :=
  ((projectiveBimoduleLocalizer (R := R) (S := S) E).comp
    (projectiveBimoduleLocalizer (R := S) (S := T) F)).comp
      (projectiveBimoduleLocalizer (R := T) (S := U) H)

/-- **The right-parenthesized original tensor localizers compose.**

The same original three coefficient functors give $T_E;(T_F;T_H)$ as an
actual quasi-isomorphism localizer from `R` to `U`.

Source: derived here. -/
abbrev projectiveBimoduleTripleRightLocalizer :
    LocalizerMorphism (fgModuleQuasiIsomorphisms R) (fgModuleQuasiIsomorphisms U) :=
  (projectiveBimoduleLocalizer (R := R) (S := S) E).comp
    ((projectiveBimoduleLocalizer (R := S) (S := T) F).comp
      (projectiveBimoduleLocalizer (R := T) (S := U) H))

/-- **The left-parenthesized original tensor has its actual localized functor.**

Native localization gives $D_L$ from $(T_E;T_F);T_H$ using the original
quotient functors $Q_R,Q_U$.

Source: derived here. -/
abbrev projectiveBimoduleTripleLeftDerived : FGModuleDerived R ⥤ FGModuleDerived U :=
  (projectiveBimoduleTripleLeftLocalizer (R := R) (S := S) (T := T) (U := U) E F H).localizedFunctor
    (fgModuleDerivedQ R) (fgModuleDerivedQ U)

/-- **The right-parenthesized original tensor has its actual localized functor.**

Native localization gives $D_R$ from $T_E;(T_F;T_H)$ with the same
original quotient functors and the same actual three coefficients.

Source: derived here. -/
abbrev projectiveBimoduleTripleRightDerived : FGModuleDerived R ⥤ FGModuleDerived U :=
  (projectiveBimoduleTripleRightLocalizer (R := R) (S := S) (T := T) (U := U) E F H).localizedFunctor
    (fgModuleDerivedQ R) (fgModuleDerivedQ U)

/-- **The left triple has the native lifting of its original bounded functor.**

The source of $D_L$ is $((T_E;T_F);T_H);Q_U$, without an extra model choice.

Source: derived here. -/
instance projectiveBimoduleTripleLeftLifting :
    Localization.Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      (((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
        bimoduleTensor (R := T) (S := U) H) ⋙ fgModuleDerivedQ U)
      (projectiveBimoduleTripleLeftDerived (R := R) (S := S) (T := T) (U := U) E F H) :=
  LocalizerMorphism.liftingLocalizedFunctor
    (projectiveBimoduleTripleLeftLocalizer (R := R) (S := S) (T := T) (U := U) E F H)
    (fgModuleDerivedQ R) (fgModuleDerivedQ U)

/-- **The right triple has the native lifting of its original bounded functor.**

The source of $D_R$ is $(T_E;(T_F;T_H));Q_U$, retaining the same objects.

Source: derived here. -/
instance projectiveBimoduleTripleRightLifting :
    Localization.Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      ((bimoduleTensor (R := R) (S := S) E ⋙
        (bimoduleTensor (R := S) (S := T) F ⋙ bimoduleTensor (R := T) (S := U) H)) ⋙
        fgModuleDerivedQ U)
      (projectiveBimoduleTripleRightDerived (R := R) (S := S) (T := T) (U := U) E F H) :=
  LocalizerMorphism.liftingLocalizedFunctor
    (projectiveBimoduleTripleRightLocalizer (R := R) (S := S) (T := T) (U := U) E F H)
    (fgModuleDerivedQ R) (fgModuleDerivedQ U)

/-- **The native source associator gives the actual derived triple comparison.**

Lift the original bounded functor associator to obtain $D_L\cong D_R$.
The identity component of the source associator keeps the original ordered
tensor object and its maps.

Source: derived here. -/
def projectiveBimoduleTripleAssociator :
    projectiveBimoduleTripleLeftDerived (R := R) (S := S) (T := T) (U := U) E F H ≅
      projectiveBimoduleTripleRightDerived (R := R) (S := S) (T := T) (U := U) E F H :=
  Localization.liftNatIso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    (((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
      bimoduleTensor (R := T) (S := U) H) ⋙ fgModuleDerivedQ U)
    ((bimoduleTensor (R := R) (S := S) E ⋙
      (bimoduleTensor (R := S) (S := T) F ⋙ bimoduleTensor (R := T) (S := U) H)) ⋙
      fgModuleDerivedQ U)
    (projectiveBimoduleTripleLeftDerived (R := R) (S := S) (T := T) (U := U) E F H)
    (projectiveBimoduleTripleRightDerived (R := R) (S := S) (T := T) (U := U) E F H)
    (isoWhiskerRight
      (Functor.associator (bimoduleTensor (R := R) (S := S) E)
        (bimoduleTensor (R := S) (S := T) F) (bimoduleTensor (R := T) (S := U) H))
      (fgModuleDerivedQ U))

/-- **The actual triple reassociation is natural on all localized morphisms.**

For `a : X ⟶ Y`, the two routes from $D_LX$ to $D_RY$ agree with the
original derived associator components.

Source: derived here. -/
theorem projectiveBimoduleTripleAssociator_naturality
    {X Y : FGModuleDerived R} (a : X ⟶ Y) :
    (projectiveBimoduleTripleLeftDerived (R := R) (S := S) (T := T) (U := U) E F H).map a ≫
        (projectiveBimoduleTripleAssociator (R := R) (S := S) (T := T) (U := U) E F H).hom.app Y =
      (projectiveBimoduleTripleAssociator (R := R) (S := S) (T := T) (U := U) E F H).hom.app X ≫
        (projectiveBimoduleTripleRightDerived (R := R) (S := S) (T := T) (U := U) E F H).map a :=
  (projectiveBimoduleTripleAssociator (R := R) (S := S) (T := T) (U := U) E F H).hom.naturality a

end CochainComplex.Bounded
