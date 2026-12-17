/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleTensor

/-!
# Native composition across the original module rings

Projective right coefficients give actual quasi-isomorphism localizers for
bounded finite-module tensor. Their native composition changes from `R` to `T`
through `S`, and the two derived routes are compared by the native uniqueness
of lifting the same original bounded composite functor.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u

namespace CochainComplex.Bounded

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]
    (E F : Type u) [AddCommGroup E] [AddCommGroup F]
    [Module S E] [Module Rᵐᵒᵖ E] [SMulCommClass S Rᵐᵒᵖ E]
    [Module.Finite S E] [Module.Projective Rᵐᵒᵖ E]
    [Module T F] [Module Sᵐᵒᵖ F] [SMulCommClass T Sᵐᵒᵖ F]
    [Module.Finite T F] [Module.Projective Sᵐᵒᵖ F]

/-- **The original tensor localizers compose across their actual rings.**

The localizer from `R` to `T` is the native composite of $T_E:R\to S$ and
$T_F:S\to T$. Each factor preserves the actual quasi-isomorphisms by
projectivity of its original right coefficient.

Source: derived here. -/
abbrev projectiveBimoduleCompositeLocalizer :
    LocalizerMorphism (fgModuleQuasiIsomorphisms R) (fgModuleQuasiIsomorphisms T) :=
  (projectiveBimoduleLocalizer (R := R) (S := S) E).comp
    (projectiveBimoduleLocalizer (R := S) (S := T) F)

/-- **The actual composite localizer gives the composite derived tensor.**

Localize the original bounded composite $T_E;T_F$ at its actual quotient
functors to obtain $D_{E,F}:D^b_{\mathrm{FG}}(R)\to D^b_{\mathrm{FG}}(T)$.

Source: derived here. -/
abbrev projectiveBimoduleCompositeDerived : FGModuleDerived R ⥤ FGModuleDerived T :=
  (projectiveBimoduleCompositeLocalizer (R := R) (S := S) (T := T) E F).localizedFunctor
    (fgModuleDerivedQ R) (fgModuleDerivedQ T)

/-- **The composite derived functor retains its original bounded source.**

The native lifting compares $Q_R;D_{E,F}$ with $(T_E;T_F);Q_T$.

Source: derived here. -/
instance projectiveBimoduleCompositeDerivedLifting :
    Localization.Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      ((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
        fgModuleDerivedQ T)
      (projectiveBimoduleCompositeDerived (R := R) (S := S) (T := T) E F) :=
  LocalizerMorphism.liftingLocalizedFunctor
    (projectiveBimoduleCompositeLocalizer (R := R) (S := S) (T := T) E F)
    (fgModuleDerivedQ R) (fgModuleDerivedQ T)

/-- **The two successive derived functors lift the same original composite.**

Native associators and the two earned factorization isomorphisms give
$Q_R;(D_E;D_F)\cong(T_E;T_F);Q_T$, retaining all original tensor maps.

Source: derived here. -/
def projectiveBimoduleSuccessiveFactors :
    fgModuleDerivedQ R ⋙
        (projectiveBimoduleDerived (R := R) (S := S) E ⋙
          projectiveBimoduleDerived (R := S) (S := T) F) ≅
      (bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
        fgModuleDerivedQ T :=
  (Functor.associator (fgModuleDerivedQ R)
      (projectiveBimoduleDerived (R := R) (S := S) E)
      (projectiveBimoduleDerived (R := S) (S := T) F)).symm ≪≫
    isoWhiskerRight (projectiveBimoduleDerivedFactors E)
      (projectiveBimoduleDerived (R := S) (S := T) F) ≪≫
    Functor.associator (bimoduleTensor (R := R) (S := S) E) (fgModuleDerivedQ S)
      (projectiveBimoduleDerived (R := S) (S := T) F) ≪≫
    isoWhiskerLeft (bimoduleTensor (R := R) (S := S) E)
      (projectiveBimoduleDerivedFactors F) ≪≫
    (Functor.associator (bimoduleTensor (R := R) (S := S) E)
      (bimoduleTensor (R := S) (S := T) F) (fgModuleDerivedQ T)).symm

/-- **Successive derived tensor has the actual composite-source lifting.**

The preceding earned source Iso supplies the native lifting instance for
$D_E;D_F$, with no desired composite-isomorphism premise.

Source: derived here. -/
instance projectiveBimoduleSuccessiveLifting :
    Localization.Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      ((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
        fgModuleDerivedQ T)
      (projectiveBimoduleDerived (R := R) (S := S) E ⋙
        projectiveBimoduleDerived (R := S) (S := T) F) :=
  ⟨projectiveBimoduleSuccessiveFactors (R := R) (S := S) (T := T) E F⟩

/-- **Native localization compares composite and successive derived tensor.**

Lift the identity of the same original bounded composite to obtain the
earned natural Iso $D_{E,F}\cong D_E;D_F$.

Source: derived here. -/
def projectiveBimoduleCompositionIso :
    projectiveBimoduleCompositeDerived (R := R) (S := S) (T := T) E F ≅
      projectiveBimoduleDerived (R := R) (S := S) E ⋙
        projectiveBimoduleDerived (R := S) (S := T) F :=
  Localization.liftNatIso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    ((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
      fgModuleDerivedQ T)
    ((bimoduleTensor (R := R) (S := S) E ⋙ bimoduleTensor (R := S) (S := T) F) ⋙
      fgModuleDerivedQ T)
    (projectiveBimoduleCompositeDerived (R := R) (S := S) (T := T) E F)
    (projectiveBimoduleDerived (R := R) (S := S) E ⋙
      projectiveBimoduleDerived (R := S) (S := T) F) (Iso.refl _)

/-- **The composition comparison is natural on actual localized source maps.**

For `a : X ⟶ Y`, applying $D_{E,F}$ and then the comparison agrees with
the comparison followed by the successive original derived tensor maps.

Source: derived here. -/
theorem projectiveBimoduleCompositionIso_naturality
    {X Y : FGModuleDerived R} (a : X ⟶ Y) :
    (projectiveBimoduleCompositeDerived (R := R) (S := S) (T := T) E F).map a ≫
        (projectiveBimoduleCompositionIso (R := R) (S := S) (T := T) E F).hom.app Y =
      (projectiveBimoduleCompositionIso (R := R) (S := S) (T := T) E F).hom.app X ≫
        (projectiveBimoduleDerived (R := S) (S := T) F).map
          ((projectiveBimoduleDerived (R := R) (S := S) E).map a) :=
  (projectiveBimoduleCompositionIso (R := R) (S := S) (T := T) E F).hom.naturality a

end CochainComplex.Bounded
