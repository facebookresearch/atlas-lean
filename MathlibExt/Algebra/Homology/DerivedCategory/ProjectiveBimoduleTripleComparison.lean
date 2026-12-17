/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleAssociativity

/-!
# Actual three-stage bounded-derived tensor comparisons

Both parenthesizations of the three native derived tensor functors lift their
original bounded tensor composites. Native uniqueness gives explicit comparisons
to the actual localized triple functors and an earned derived reassociation.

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

/-- **The left successive triple keeps the original bounded source.**

The earned comparisons give
$Q_R;((D_E;D_F);D_H)\cong((T_E;T_F);T_H);Q_U$ by native associators.

Source: derived here. -/
def projectiveBimoduleTripleSuccessiveLeftFactors :
    fgModuleDerivedQ R ⋙
        ((projectiveBimoduleDerived (R := R) (S := S) E ⋙
          projectiveBimoduleDerived (R := S) (S := T) F) ⋙
          projectiveBimoduleDerived (R := T) (S := U) H) ≅
      ((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
        bimoduleTensor (R := T) (S := U) H) ⋙ fgModuleDerivedQ U :=
  (Functor.associator (fgModuleDerivedQ R)
      (projectiveBimoduleDerived (R := R) (S := S) E ⋙
        projectiveBimoduleDerived (R := S) (S := T) F)
      (projectiveBimoduleDerived (R := T) (S := U) H)).symm ≪≫
    isoWhiskerRight (projectiveBimoduleSuccessiveFactors E F)
      (projectiveBimoduleDerived (R := T) (S := U) H) ≪≫
    Functor.associator
      (bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F)
      (fgModuleDerivedQ T) (projectiveBimoduleDerived (R := T) (S := U) H) ≪≫
    isoWhiskerLeft
      (bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F)
      (projectiveBimoduleDerivedFactors H) ≪≫
    (Functor.associator
      (bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F)
      (bimoduleTensor (R := T) (S := U) H) (fgModuleDerivedQ U)).symm

/-- **The right successive triple keeps the same original coefficient order.**

The actual comparisons give
$Q_R;(D_E;(D_F;D_H))\cong(T_E;(T_F;T_H));Q_U$ with the original three functors.

Source: derived here. -/
def projectiveBimoduleTripleSuccessiveRightFactors :
    fgModuleDerivedQ R ⋙
        (projectiveBimoduleDerived (R := R) (S := S) E ⋙
          (projectiveBimoduleDerived (R := S) (S := T) F ⋙
            projectiveBimoduleDerived (R := T) (S := U) H)) ≅
      (bimoduleTensor (R := R) (S := S) E ⋙
        (bimoduleTensor (R := S) (S := T) F ⋙ bimoduleTensor (R := T) (S := U) H)) ⋙
        fgModuleDerivedQ U :=
  (Functor.associator (fgModuleDerivedQ R)
      (projectiveBimoduleDerived (R := R) (S := S) E)
      (projectiveBimoduleDerived (R := S) (S := T) F ⋙
        projectiveBimoduleDerived (R := T) (S := U) H)).symm ≪≫
    isoWhiskerRight (projectiveBimoduleDerivedFactors E)
      (projectiveBimoduleDerived (R := S) (S := T) F ⋙
        projectiveBimoduleDerived (R := T) (S := U) H) ≪≫
    Functor.associator (bimoduleTensor (R := R) (S := S) E) (fgModuleDerivedQ S)
      (projectiveBimoduleDerived (R := S) (S := T) F ⋙
        projectiveBimoduleDerived (R := T) (S := U) H) ≪≫
    isoWhiskerLeft (bimoduleTensor (R := R) (S := S) E)
      (projectiveBimoduleSuccessiveFactors F H) ≪≫
    (Functor.associator (bimoduleTensor (R := R) (S := S) E)
      (bimoduleTensor (R := S) (S := T) F ⋙ bimoduleTensor (R := T) (S := U) H)
      (fgModuleDerivedQ U)).symm

/-- **The left successive triple has its native original-source lifting.**

The previous earned Iso supplies the native lifting data for $(D_E;D_F);D_H$.

Source: derived here. -/
instance projectiveBimoduleTripleSuccessiveLeftLifting :
    Localization.Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      (((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
        bimoduleTensor (R := T) (S := U) H) ⋙ fgModuleDerivedQ U)
      ((projectiveBimoduleDerived (R := R) (S := S) E ⋙
        projectiveBimoduleDerived (R := S) (S := T) F) ⋙
        projectiveBimoduleDerived (R := T) (S := U) H) :=
  ⟨projectiveBimoduleTripleSuccessiveLeftFactors E F H⟩

/-- **The right successive triple has its native original-source lifting.**

The previous earned Iso supplies the native lifting data for $D_E;(D_F;D_H)$.

Source: derived here. -/
instance projectiveBimoduleTripleSuccessiveRightLifting :
    Localization.Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      ((bimoduleTensor (R := R) (S := S) E ⋙
        (bimoduleTensor (R := S) (S := T) F ⋙ bimoduleTensor (R := T) (S := U) H)) ⋙
        fgModuleDerivedQ U)
      (projectiveBimoduleDerived (R := R) (S := S) E ⋙
        (projectiveBimoduleDerived (R := S) (S := T) F ⋙
          projectiveBimoduleDerived (R := T) (S := U) H)) :=
  ⟨projectiveBimoduleTripleSuccessiveRightFactors E F H⟩

/-- **The actual left localized triple compares to the left successive tensor.**

Native lifting of the original source identity gives
$D_L\cong(D_E;D_F);D_H$.

Source: derived here. -/
def projectiveBimoduleTripleLeftComparison :
    projectiveBimoduleTripleLeftDerived (R := R) (S := S) (T := T) (U := U) E F H ≅
      (projectiveBimoduleDerived (R := R) (S := S) E ⋙
        projectiveBimoduleDerived (R := S) (S := T) F) ⋙
        projectiveBimoduleDerived (R := T) (S := U) H :=
  Localization.liftNatIso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    (((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
      bimoduleTensor (R := T) (S := U) H) ⋙ fgModuleDerivedQ U)
    (((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
      bimoduleTensor (R := T) (S := U) H) ⋙ fgModuleDerivedQ U)
    (projectiveBimoduleTripleLeftDerived (R := R) (S := S) (T := T) (U := U) E F H)
    ((projectiveBimoduleDerived (R := R) (S := S) E ⋙
      projectiveBimoduleDerived (R := S) (S := T) F) ⋙
      projectiveBimoduleDerived (R := T) (S := U) H) (Iso.refl _)

/-- **The actual right localized triple compares to the right successive tensor.**

Native lifting of the same original source identity gives
$D_R\cong D_E;(D_F;D_H)$.

Source: derived here. -/
def projectiveBimoduleTripleRightComparison :
    projectiveBimoduleTripleRightDerived (R := R) (S := S) (T := T) (U := U) E F H ≅
      projectiveBimoduleDerived (R := R) (S := S) E ⋙
        (projectiveBimoduleDerived (R := S) (S := T) F ⋙
          projectiveBimoduleDerived (R := T) (S := U) H) :=
  Localization.liftNatIso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    ((bimoduleTensor (R := R) (S := S) E ⋙
      (bimoduleTensor (R := S) (S := T) F ⋙ bimoduleTensor (R := T) (S := U) H)) ⋙
        fgModuleDerivedQ U)
    ((bimoduleTensor (R := R) (S := S) E ⋙
      (bimoduleTensor (R := S) (S := T) F ⋙ bimoduleTensor (R := T) (S := U) H)) ⋙
        fgModuleDerivedQ U)
    (projectiveBimoduleTripleRightDerived (R := R) (S := S) (T := T) (U := U) E F H)
    (projectiveBimoduleDerived (R := R) (S := S) E ⋙
      (projectiveBimoduleDerived (R := S) (S := T) F ⋙
        projectiveBimoduleDerived (R := T) (S := U) H)) (Iso.refl _)

/-- **Successive native reassociation gives an earned localized comparison.**

The two actual triple comparisons and the native functor associator give
a natural Iso $D_L\cong D_R$ with the same original coefficient order.
This is a comparison construction, not an assertion of an unproved pentagon.

Source: derived here. -/
def projectiveBimoduleSuccessiveTripleAssociator :
    projectiveBimoduleTripleLeftDerived (R := R) (S := S) (T := T) (U := U) E F H ≅
      projectiveBimoduleTripleRightDerived (R := R) (S := S) (T := T) (U := U) E F H :=
  projectiveBimoduleTripleLeftComparison E F H ≪≫
    Functor.associator (projectiveBimoduleDerived (R := R) (S := S) E)
      (projectiveBimoduleDerived (R := S) (S := T) F)
      (projectiveBimoduleDerived (R := T) (S := U) H) ≪≫
    (projectiveBimoduleTripleRightComparison E F H).symm

end CochainComplex.Bounded
