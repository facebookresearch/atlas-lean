/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonHomotopy
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionHomotopyExtAction
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoherence

/-!
# Naturality homotopies for augmented resolution comparisons

Let $P,P'\to X$ and $Q,Q'\to Y$ be projective resolutions in an abelian category.
Choose augmented identity comparisons $\phi_X:P\to P'$ and $\phi_Y:Q\to Q'$.
For any augmented lifts $a:P\to Q$ and $b:P'\to Q'$ of $f:X\to Y$, the cochain
naturality square $\phi_Ya\simeq b\phi_X$ has a comparison homotopy.

If $\psi_X:P'\to P$ is an augmented reverse comparison, transport gives
$\phi_Ya\psi_X\simeq b$. Hence the transported chain map represents the existing
supplied-model functor map and induces the same Ext action as $a$. These statements
retain all supplied chain maps, rather than selecting replacement representatives.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (P P' : ProjectiveResolution X) (Q Q' : ProjectiveResolution Y)

/-- Let $P,P'\to X$ and $Q,Q'\to Y$ be projective resolutions, with augmented
identity comparisons $\phi_X,\phi_Y$. Any augmented lifts $a:P\to Q$ and $b:P'\to Q'$
of $f:X\to Y$ satisfy the cochain naturality square $\phi_Ya\simeq b\phi_X$.

Source: derived here.
-/
def comparisonNaturalityHomotopy
    (φX : ProjectiveResolution.Hom P P' (𝟙 X))
    (φY : ProjectiveResolution.Hom Q Q' (𝟙 Y)) {f : X ⟶ Y}
    (a : ProjectiveResolution.Hom P Q f) (b : ProjectiveResolution.Hom P' Q' f) :
    Homotopy (a.hom ≫ φY.hom) (φX.hom ≫ b.hom) := by
  let left : ProjectiveResolution.Hom P Q' f :=
    (a.comp φY).cast (Category.comp_id f)
  let right : ProjectiveResolution.Hom P Q' f :=
    (φX.comp b).cast (Category.id_comp f)
  exact liftHomotopy f left.hom right.hom left.hom_comp_π right.hom_comp_π

/-- For projective resolutions $P,P'\to X$ and $Q,Q'\to Y$, augmented comparisons
and augmented lifts $a,b$ of $f:X\to Y$, the classes of $\phi_Ya$ and $b\phi_X$
are equal in the homotopy category.

Source: derived here.
-/
theorem comparisonNaturality_quotient
    (φX : ProjectiveResolution.Hom P P' (𝟙 X))
    (φY : ProjectiveResolution.Hom Q Q' (𝟙 Y)) {f : X ⟶ Y}
    (a : ProjectiveResolution.Hom P Q f) (b : ProjectiveResolution.Hom P' Q' f) :
    (HomotopyCategory.quotient C _).map (a.hom ≫ φY.hom) =
      (HomotopyCategory.quotient C _).map (φX.hom ≫ b.hom) :=
  HomotopyCategory.eq_of_homotopy _ _
    (comparisonNaturalityHomotopy P P' Q Q' φX φY a b)

/-- Let $P,P'\to X$ and $Q,Q'\to Y$ be projective resolutions and $\phi_X,\psi_X$
augmented comparisons in both directions over $1_X$. For an augmented comparison
$\phi_Y:Q\to Q'$ and lifts $a,b$ of $f:X\to Y$, transport satisfies
$\phi_Ya\psi_X\simeq b$.

Source: derived here.
-/
def comparisonNaturalityConjugateHomotopy
    (φX : ProjectiveResolution.Hom P P' (𝟙 X))
    (ψX : ProjectiveResolution.Hom P' P (𝟙 X))
    (φY : ProjectiveResolution.Hom Q Q' (𝟙 Y)) {f : X ⟶ Y}
    (a : ProjectiveResolution.Hom P Q f) (b : ProjectiveResolution.Hom P' Q' f) :
    Homotopy (ψX.hom ≫ a.hom ≫ φY.hom) b.hom := by
  let eX := comparisonEquivOfHoms P P' φX ψX
  have h₁ : Homotopy (ψX.hom ≫ a.hom ≫ φY.hom)
      ((ψX.hom ≫ φX.hom) ≫ b.hom) := by
    simpa only [Category.assoc] using
      (comparisonNaturalityHomotopy P P' Q Q' φX φY a b).compLeft ψX.hom
  have h₂ : Homotopy ((ψX.hom ≫ φX.hom) ≫ b.hom) b.hom :=
    eX.homotopyInvHomId.compRightId b.hom
  exact h₁.trans h₂

/-- For supplied projective-resolution families $P,Q$, identity comparisons and
augmented lifts $a:P_X\to P_Y$, $b:Q_X\to Q_Y$ of $f:X\to Y$, the transported
cochain map $\phi_Ya\psi_X$ represents $\widehat Q(f)$, where $\widehat Q$ is the
homotopy-category model functor supplied by $Q$.

Source: derived here.
-/
theorem suppliedModels_map_conjugated_given_homs
    (P Q : ∀ X : C, ProjectiveResolution X) {X Y : C}
    (φX : ProjectiveResolution.Hom (P X) (Q X) (𝟙 X))
    (ψX : ProjectiveResolution.Hom (Q X) (P X) (𝟙 X))
    (φY : ProjectiveResolution.Hom (P Y) (Q Y) (𝟙 Y)) {f : X ⟶ Y}
    (a : ProjectiveResolution.Hom (P X) (P Y) f)
    (b : ProjectiveResolution.Hom (Q X) (Q Y) f) :
    (suppliedModels Q).map f =
      (HomotopyCategory.quotient C _).map (ψX.hom ≫ a.hom ≫ φY.hom) := by
  rw [suppliedModels_map_of_hom Q b]
  exact (HomotopyCategory.eq_of_homotopy _ _
    (comparisonNaturalityConjugateHomotopy (P X) (Q X) (P Y) (Q Y) φX ψX φY a b)).symm

variable [HasExt.{w} C]
variable {M : C}

/-- For projective resolutions of $X,Y$ and augmented comparison maps, the two
cochain routes $\phi_Ya$ and $b\phi_X$ in the naturality square induce the same
source action on every $\xi\in\operatorname{Ext}^n(Y,M)$.

Source: derived here.
-/
theorem comparisonNaturality_chainExtAction
    (φX : ProjectiveResolution.Hom P P' (𝟙 X))
    (φY : ProjectiveResolution.Hom Q Q' (𝟙 Y)) {f : X ⟶ Y}
    (a : ProjectiveResolution.Hom P Q f) (b : ProjectiveResolution.Hom P' Q' f)
    (n : ℕ) (ξ : Ext.{w} Y M n) :
    chainExtAction P Q' (a.hom ≫ φY.hom) M n ξ =
      chainExtAction P Q' (φX.hom ≫ b.hom) M n ξ :=
  chainExtAction_homotopy P Q'
    (comparisonNaturalityHomotopy P P' Q Q' φX φY a b) n ξ

/-- Given projective resolutions $P,P'\to X$, $Q,Q'\to Y$ and augmented comparison
maps over identity, the transported lift $\phi_Ya\psi_X$ of $f:X\to Y$ acts on
$\operatorname{Ext}^n(Y,M)$ by the source map $f^*$, the same action as $a$.

Source: derived here.
-/
theorem comparisonNaturalityConjugate_chainExtAction
    (φX : ProjectiveResolution.Hom P P' (𝟙 X))
    (ψX : ProjectiveResolution.Hom P' P (𝟙 X))
    (φY : ProjectiveResolution.Hom Q Q' (𝟙 Y)) {f : X ⟶ Y}
    (a : ProjectiveResolution.Hom P Q f) (b : ProjectiveResolution.Hom P' Q' f)
    (n : ℕ) (ξ : Ext.{w} Y M n) :
    chainExtAction P' Q' (ψX.hom ≫ a.hom ≫ φY.hom) M n ξ =
      chainExtAction P Q a.hom M n ξ := by
  calc
    _ = chainExtAction P' Q' b.hom M n ξ :=
      chainExtAction_homotopy P' Q'
        (comparisonNaturalityConjugateHomotopy P P' Q Q' φX ψX φY a b) n ξ
    _ = (Ext.mk₀ f).comp ξ (zero_add n) := chainExtAction_of_hom P' Q' b n ξ
    _ = _ := (chainExtAction_of_hom P Q a n ξ).symm

end CategoryTheory.ProjectiveResolution
