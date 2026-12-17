/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveBimoduleComposition
public import Mathlib.Algebra.Module.Opposite

/-!
# Actual regular-coefficient units of projective derived tensor

The regular right module is projective over the opposite ring by the original
opposite-vector linear equivalence. Native localization of the original
bounded regular tensor Iso therefore gives a derived unit over arbitrary rings.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory MulOpposite

universe u

namespace CochainComplex.Bounded

variable (R : Type u) [Ring R]

/-- **The regular right module is the original opposite-ring regular module.**

The map $x\mapsto x^{\mathrm{op}}$ is `Rᵐᵒᵖ`-linear from the original
regular right `R`-module to the regular left opposite-ring module.

Source: derived here. -/
def rightRegularOppositeEquiv : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun := op
  invFun := unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The original regular right coefficient is projective.**

Transport projectivity of the opposite ring's actual rank-one free module
along `rightRegularOppositeEquiv`; no derived-outcome premise is used.

Source: derived here. -/
instance rightRegularProjective : Module.Projective Rᵐᵒᵖ R :=
  Module.Projective.of_equiv' (rightRegularOppositeEquiv R)

/-- **The actual quotient functor lifts through the identity target.**

For $Q_R$, the native right-unitor Iso gives $Q_R;\mathrm{Id}\cong Q_R$.

Source: derived here. -/
instance fgDerivedIdentityLifting :
    Localization.Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      (fgModuleDerivedQ R) (𝟭 (FGModuleDerived R)) :=
  ⟨Functor.rightUnitor (fgModuleDerivedQ R)⟩

/-- **The regular coefficient gives the actual derived tensor unit.**

Native lifting of the original bounded Iso $T_R\cong\mathrm{Id}$ gives
$D_R\cong\mathrm{Id}_{D^b_{\mathrm{FG}}(R)}$ over an arbitrary ring `R`.

Source: derived here. -/
def projectiveBimoduleRegularIso :
    projectiveBimoduleDerived (R := R) (S := R) R ≅ 𝟭 (FGModuleDerived R) :=
  Localization.liftNatIso (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
    (bimoduleTensor (R := R) (S := R) R ⋙ fgModuleDerivedQ R)
    (fgModuleDerivedQ R)
    (projectiveBimoduleDerived (R := R) (S := R) R) (𝟭 (FGModuleDerived R))
    (isoWhiskerRight (bimoduleTensorRegularIso R) (fgModuleDerivedQ R) ≪≫
      Functor.leftUnitor (fgModuleDerivedQ R))

/-- **The derived regular unit is natural on original localized morphisms.**

For `a : X ⟶ Y`, applying the regular derived tensor and then its unit
equals its unit followed by the same original localized map `a`.

Source: derived here. -/
theorem projectiveBimoduleRegularIso_naturality {X Y : FGModuleDerived R} (a : X ⟶ Y) :
    (projectiveBimoduleDerived (R := R) (S := R) R).map a ≫
        (projectiveBimoduleRegularIso R).hom.app Y =
      (projectiveBimoduleRegularIso R).hom.app X ≫ a :=
  (projectiveBimoduleRegularIso R).hom.naturality a

variable {R S : Type u} [Ring R] [Ring S]
    (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
    [SMulCommClass S Rᵐᵒᵖ E] [Module.Finite S E] [Module.Projective Rᵐᵒᵖ E]

/-- **Composing with the target regular coefficient gives the original derived tensor.**

The native composite localizer for $R\xrightarrow{E}S\xrightarrow{S}S$
is isomorphic to $D_E$, using the earned composition and regular-unit Isos.

Source: derived here. -/
def projectiveBimoduleRightUnitIso :
    projectiveBimoduleCompositeDerived (R := R) (S := S) (T := S) E S ≅
      projectiveBimoduleDerived (R := R) (S := S) E :=
  projectiveBimoduleCompositionIso (R := R) (S := S) (T := S) E S ≪≫
    isoWhiskerLeft (projectiveBimoduleDerived (R := R) (S := S) E)
      (projectiveBimoduleRegularIso S) ≪≫
    Functor.rightUnitor (projectiveBimoduleDerived (R := R) (S := S) E)

/-- **Composing the source regular coefficient gives the original derived tensor.**

The native composite for $R\xrightarrow{R}R\xrightarrow{E}S$ is isomorphic
to $D_E$, preserving the original coefficient and all localized maps.

Source: derived here. -/
def projectiveBimoduleLeftUnitIso :
    projectiveBimoduleCompositeDerived (R := R) (S := R) (T := S) R E ≅
      projectiveBimoduleDerived (R := R) (S := S) E :=
  projectiveBimoduleCompositionIso (R := R) (S := R) (T := S) R E ≪≫
    isoWhiskerRight (projectiveBimoduleRegularIso R)
      (projectiveBimoduleDerived (R := R) (S := S) E) ≪≫
    Functor.leftUnitor (projectiveBimoduleDerived (R := R) (S := S) E)

end CochainComplex.Bounded
