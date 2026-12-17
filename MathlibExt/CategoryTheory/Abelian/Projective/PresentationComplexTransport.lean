/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplex
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
**Functor and isomorphism transport of the two-term presentation complex.**

For a short complex $P_1\xrightarrow dP_0\to X$, the existing presentation complex
places $P_0$ in degree zero, $P_1$ in degree one, and zero objects above degree one.
An additive functor maps this complex to the presentation complex of the mapped
short complex, using its canonical zero-object isomorphism in higher degrees.

An isomorphism of short complexes gives an isomorphism of the two-term complexes.
Its degree-zero component is the middle presentation component and its degree-one
component is the first presentation component. The original augmentation commutes
with the third component of the given short-complex isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ProjectiveResolution

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Mapped degreewise presentation objects.**

For an additive $F:C\to D$ and a short complex $S$ in an abelian category $C$,
the component comparison from $F$ of its presentation complex to the presentation
complex of $F(S)$ is the identity in degrees zero and one and the canonical
$F(0)\simeq0$ in every higher degree.

Source: derived here.
-/
def presentationComplexMapComponentIso (F : C ⥤ D) [F.Additive]
    (S : ShortComplex C) : ∀ n : ℕ,
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (presentationComplex S)).X n ≅
      (presentationComplex (S.map F)).X n
  | 0 => Iso.refl _
  | 1 => Iso.refl _
  | _ + 2 => Functor.mapZeroObject F

/-- **Commutation of additive functors with the presentation complex.**

For an additive $F:C\to D$ and a short complex $S$ in an abelian category,
the degreewise identity and zero-object comparisons construct
$F(\operatorname{pres}(S))\simeq\operatorname{pres}(F(S))$.
The comparison preserves the only potentially nonzero differential in degrees $1\to0$.

Source: derived here.
-/
def presentationComplexMapIso (F : C ⥤ D) [F.Additive] (S : ShortComplex C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (presentationComplex S) ≅
      presentationComplex (S.map F) :=
  HomologicalComplex.Hom.isoOfComponents (presentationComplexMapComponentIso F S) (by
    intro i j hij
    have h : j + 1 = i := hij
    subst i
    cases j with
    | zero =>
      change (𝟙 _) ≫ (presentationComplex (S.map F)).d 1 0 =
        F.map ((presentationComplex S).d 1 0) ≫ (𝟙 _)
      rw [presentationComplex_d_zero, presentationComplex_d_zero]
      simp only [Category.id_comp, Category.comp_id]
    | succ n =>
      change (presentationComplexMapComponentIso F S (n + 2)).hom ≫
          (presentationComplex (S.map F)).d (n + 2) (n + 1) =
        F.map ((presentationComplex S).d (n + 2) (n + 1)) ≫
          (presentationComplexMapComponentIso F S (n + 1)).hom
      rw [presentationComplex_d_succ, presentationComplex_d_succ, F.map_zero]
      simp only [CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp])

/-- **Degree-zero mapped presentation component.**

For additive $F:C\to D$ and a short complex $S$, the comparison
$F(\operatorname{pres}(S))\simeq\operatorname{pres}(F(S))$ is the identity on $F(S.X_2)$.

Source: derived here.
-/
theorem presentationComplexMapIso_hom_f_zero (F : C ⥤ D) [F.Additive] (S : ShortComplex C) :
    (presentationComplexMapIso F S).hom.f 0 = 𝟙 (F.obj S.X₂) := rfl

/-- **Degree-one mapped presentation component.**

For additive $F:C\to D$ and a short complex $S$, the comparison
$F(\operatorname{pres}(S))\simeq\operatorname{pres}(F(S))$ is the identity on $F(S.X_1)$.

Source: derived here.
-/
theorem presentationComplexMapIso_hom_f_one (F : C ⥤ D) [F.Additive] (S : ShortComplex C) :
    (presentationComplexMapIso F S).hom.f 1 = 𝟙 (F.obj S.X₁) := rfl

/-- **Presentation components of a short-complex isomorphism.**

For $e:S\simeq S'$ in short complexes of an abelian category, the two-term
presentation comparison uses $e_2$ in degree zero, $e_1$ in degree one,
and the identity on the zero object in all higher degrees.

Source: derived here.
-/
def presentationComplexOfIsoComponent {S S' : ShortComplex C} (e : S ≅ S') :
    ∀ n : ℕ, (presentationComplex S).X n ≅ (presentationComplex S').X n
  | 0 => (ShortComplex.π₂ : ShortComplex C ⥤ C).mapIso e
  | 1 => (ShortComplex.π₁ : ShortComplex C ⥤ C).mapIso e
  | _ + 2 => Iso.refl _

/-- **Presentation complex of an isomorphic presentation.**

For an isomorphism $e:S\simeq S'$ of short complexes in an abelian category,
the first two components and identity zero components construct
$\operatorname{pres}(S)\simeq\operatorname{pres}(S')$.
Its differential square is the first square of $e$.

Source: derived here.
-/
def presentationComplexOfIso {S S' : ShortComplex C} (e : S ≅ S') :
    presentationComplex S ≅ presentationComplex S' :=
  HomologicalComplex.Hom.isoOfComponents (presentationComplexOfIsoComponent e) (by
    intro i j hij
    have h : j + 1 = i := hij
    subst i
    cases j with
    | zero =>
      change e.hom.τ₁ ≫ (presentationComplex S').d 1 0 =
        (presentationComplex S).d 1 0 ≫ e.hom.τ₂
      rw [presentationComplex_d_zero, presentationComplex_d_zero]
      exact e.hom.comm₁₂
    | succ n =>
      simp only [presentationComplex_d_succ, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp])

/-- **Degree-zero component of presentation isomorphism transport.**

For $e:S\simeq S'$ of short complexes, the induced presentation-complex map
is $e_2:S.X_2\to S'.X_2$ in degree zero.

Source: derived here.
-/
theorem presentationComplexOfIso_hom_f_zero {S S' : ShortComplex C} (e : S ≅ S') :
    (presentationComplexOfIso e).hom.f 0 = e.hom.τ₂ := rfl

/-- **Degree-one component of presentation isomorphism transport.**

For $e:S\simeq S'$ of short complexes, the induced presentation-complex map
is $e_1:S.X_1\to S'.X_1$ in degree one.

Source: derived here.
-/
theorem presentationComplexOfIso_hom_f_one {S S' : ShortComplex C} (e : S ≅ S') :
    (presentationComplexOfIso e).hom.f 1 = e.hom.τ₁ := rfl

/-- **Augmentation compatibility of presentation isomorphism transport.**

For $e:S\simeq S'$ of short complexes, the induced two-term comparison
commutes with the presentation augmentations and the third component
$e_3:S.X_3\to S'.X_3$. The augmentation endpoints are the original degree-zero single complexes.

Source: derived here.
-/
@[reassoc]
theorem presentationComplexOfIso_augmentation {S S' : ShortComplex C} (e : S ≅ S') :
    (presentationComplexOfIso e).hom ≫ presentationAugmentation S' =
      presentationAugmentation S ≫ (ChainComplex.single₀ C).map e.hom.τ₃ := by
  apply (ChainComplex.toSingle₀Equiv (presentationComplex S) S'.X₃).injective
  apply Subtype.ext
  change ((presentationComplexOfIso e).hom ≫ presentationAugmentation S').f 0 =
    (presentationAugmentation S ≫ (ChainComplex.single₀ C).map e.hom.τ₃).f 0
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    presentationComplexOfIso_hom_f_zero, presentationAugmentation_f_zero,
    presentationAugmentation_f_zero]
  change e.hom.τ₂ ≫ S'.g = S.g ≫ e.hom.τ₃
  exact e.hom.comm₂₃

end CategoryTheory.ProjectiveResolution
