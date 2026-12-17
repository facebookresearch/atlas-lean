/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplexTransport
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison

/-!
**Explicit morphisms of the two-term projective presentation complex.**

For a morphism $\phi:S\to S'$ of short complexes, the existing two-term
presentation complex receives the chain map with degree-zero component $\phi_2$,
degree-one component $\phi_1$, and zero components above degree one.
The first presentation square is the only potentially nonzero differential square.

The chain map preserves identities, composition and the original augmentations.
For short exact projective presentations it gives a supplied
projective-resolution morphism with base map $\phi_3$.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ProjectiveResolution

universe u v uD vD

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Degreewise map of a presentation morphism.**

For a short-complex morphism $\phi:S\to S'$ in an abelian category, the
degreewise map of the two-term presentation complexes is $\phi_2$ in degree zero,
$\phi_1$ in degree one, and zero in every higher degree.

Source: derived here.
-/
def presentationComplexMapComponent {S S' : ShortComplex C} (φ : S ⟶ S') :
    ∀ n : ℕ, (presentationComplex S).X n ⟶ (presentationComplex S').X n
  | 0 => φ.τ₂
  | 1 => φ.τ₁
  | _ + 2 => 0

/-- **Explicit chain map of a presentation morphism.**

For $\phi:S\to S'$ of short complexes in an abelian category, the first
presentation square defines a chain map between their two-term presentation complexes.
The components are $\phi_2,\phi_1,0,\ldots$ in degrees $0,1,2,\ldots$.

Source: derived here.
-/
def presentationComplexMap {S S' : ShortComplex C} (φ : S ⟶ S') :
    presentationComplex S ⟶ presentationComplex S' where
  f := presentationComplexMapComponent φ
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst i
    cases j with
    | zero =>
      change φ.τ₁ ≫ (presentationComplex S').d 1 0 =
        (presentationComplex S).d 1 0 ≫ φ.τ₂
      rw [presentationComplex_d_zero, presentationComplex_d_zero]
      exact φ.comm₁₂
    | succ n =>
      simp only [presentationComplex_d_succ, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

/-- **Degree-zero presentation-map component.**

For $\phi:S\to S'$ of short complexes, the induced two-term chain map
has degree-zero component $\phi_2:S.X_2\to S'.X_2$.

Source: derived here.
-/
theorem presentationComplexMap_f_zero {S S' : ShortComplex C} (φ : S ⟶ S') :
    (presentationComplexMap φ).f 0 = φ.τ₂ := rfl

/-- **Degree-one presentation-map component.**

For $\phi:S\to S'$ of short complexes, the induced two-term chain map
has degree-one component $\phi_1:S.X_1\to S'.X_1$.

Source: derived here.
-/
theorem presentationComplexMap_f_one {S S' : ShortComplex C} (φ : S ⟶ S') :
    (presentationComplexMap φ).f 1 = φ.τ₁ := rfl

/-- **Higher presentation-map components vanish.**

For $\phi:S\to S'$ of short complexes, the chain map of their two-term
presentation complexes is zero in degree $n+2$ for every natural $n$.

Source: derived here.
-/
theorem presentationComplexMap_f_succ_succ {S S' : ShortComplex C} (φ : S ⟶ S') (n : ℕ) :
    (presentationComplexMap φ).f (n + 2) = 0 := rfl

/-- **Zero presentation morphism gives the zero chain map.**

For short complexes $S,S'$ in an abelian category, the zero short-complex morphism
induces the zero map of the existing two-term presentation complexes in every degree.

Source: derived here.
-/
theorem presentationComplexMap_zero (S S' : ShortComplex C) :
    presentationComplexMap (0 : S ⟶ S') = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => rfl

/-- **Additivity of explicit presentation chain maps.**

For short-complex morphisms $\phi,\psi:S\to S'$ in an abelian category,
the chain map of $\phi+\psi$ is the sum of the two presentation chain maps.
The first and middle components retain their original order.

Source: derived here.
-/
theorem presentationComplexMap_add {S S' : ShortComplex C} (φ ψ : S ⟶ S') :
    presentationComplexMap (φ + ψ) = presentationComplexMap φ + presentationComplexMap ψ := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (0 : (0 : C) ⟶ 0) = 0 + 0
      exact (zero_add _).symm

/-- **Negation of an explicit presentation chain map.**

For a short-complex morphism $\phi:S\to S'$ in an abelian category,
the chain map of $-\phi$ is the negative of the presentation chain map of $\phi$.

Source: derived here.
-/
theorem presentationComplexMap_neg {S S' : ShortComplex C} (φ : S ⟶ S') :
    presentationComplexMap (-φ) = -presentationComplexMap φ := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (0 : (0 : C) ⟶ 0) = -0
      exact neg_zero.symm

/-- **Subtraction of explicit presentation chain maps.**

For short-complex morphisms $\phi,\psi:S\to S'$ in an abelian category,
the chain map of $\phi-\psi$ is the difference of the two presentation chain maps.
This comparison identifies the chain difference used by the homotopy-to-zero criterion.

Source: derived here.
-/
theorem presentationComplexMap_sub {S S' : ShortComplex C} (φ ψ : S ⟶ S') :
    presentationComplexMap (φ - ψ) = presentationComplexMap φ - presentationComplexMap ψ := by
  simp only [sub_eq_add_neg, presentationComplexMap_add, presentationComplexMap_neg]

/-- **Identity presentation morphism gives the identity chain map.**

For a short complex $S$ in an abelian category, the identity morphism of $S$
induces the identity of its two-term presentation complex, including its zero objects.

Source: derived here.
-/
theorem presentationComplexMap_id (S : ShortComplex C) :
    presentationComplexMap (𝟙 S) = 𝟙 (presentationComplex S) := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => simp [presentationComplexMap, presentationComplexMapComponent,
        presentationComplex, presentationX]

/-- **Composition of explicit presentation chain maps.**

For short-complex morphisms $\phi:S\to S'$ and $\psi:S'\to S''$, the explicit
chain maps compose in the original order:
$\operatorname{pres}(\psi\phi)=\operatorname{pres}(\psi)\operatorname{pres}(\phi)$.

Source: derived here.
-/
theorem presentationComplexMap_comp {S S' S'' : ShortComplex C}
    (φ : S ⟶ S') (ψ : S' ⟶ S'') :
    presentationComplexMap φ ≫ presentationComplexMap ψ = presentationComplexMap (φ ≫ ψ) := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => simp [presentationComplexMap, presentationComplexMapComponent]

/-- **Augmentation compatibility of an explicit presentation chain map.**

For $\phi:S\to S'$ of short complexes, the two-term chain map commutes with
the original augmentations and the single-object map of $\phi_3:S.X_3\to S'.X_3$.
The required degree-zero equality is the second presentation square.

Source: derived here.
-/
@[reassoc]
theorem presentationComplexMap_augmentation {S S' : ShortComplex C} (φ : S ⟶ S') :
    presentationComplexMap φ ≫ presentationAugmentation S' =
      presentationAugmentation S ≫ (ChainComplex.single₀ C).map φ.τ₃ := by
  apply (ChainComplex.toSingle₀Equiv (presentationComplex S) S'.X₃).injective
  apply Subtype.ext
  change (presentationComplexMap φ ≫ presentationAugmentation S').f 0 =
    (presentationAugmentation S ≫ (ChainComplex.single₀ C).map φ.τ₃).f 0
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    presentationComplexMap_f_zero, presentationAugmentation_f_zero,
    presentationAugmentation_f_zero]
  change φ.τ₂ ≫ S'.g = S.g ≫ φ.τ₃
  exact φ.comm₂₃

/-- **Naturality of the presentation-complex functor comparison.**

For an additive functor $F:C\to D$ between abelian categories and
$\phi:S\to S'$ of short complexes, the comparisons
$F(\operatorname{pres}(S))\simeq\operatorname{pres}(F(S))$ commute with the
explicit chain maps of $\phi$ and its mapped presentation morphism.

Source: derived here.
-/
@[reassoc]
theorem presentationComplexMapIso_naturality
    {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    {S S' : ShortComplex C} (φ : S ⟶ S') :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (presentationComplexMap φ) ≫
        (presentationComplexMapIso F S').hom =
      (presentationComplexMapIso F S).hom ≫
        presentationComplexMap (F.mapShortComplex.map φ) := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero =>
    change F.map φ.τ₂ ≫ 𝟙 _ = 𝟙 _ ≫ F.map φ.τ₂
    simp only [Category.comp_id, Category.id_comp]
  | succ n =>
    cases n with
    | zero =>
      change F.map φ.τ₁ ≫ 𝟙 _ = 𝟙 _ ≫ F.map φ.τ₁
      simp only [Category.comp_id, Category.id_comp]
    | succ n =>
      change F.map (0 : (0 : C) ⟶ 0) ≫ (Functor.mapZeroObject F).hom =
        (Functor.mapZeroObject F).hom ≫ (0 : (0 : D) ⟶ 0)
      simp only [F.map_zero, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

/-- **Naturality under isomorphic short-complex presentations.**

For $\phi:S\to S'$, $\psi:T\to T'$ and isomorphisms $e:S\simeq T$,
$e':S'\simeq T'$ in short complexes of an abelian category, the square
$e'\phi=\psi e$ induces the corresponding square of explicit two-term
chain maps and the presentation-complex isomorphisms.

Source: derived here.
-/
@[reassoc]
theorem presentationComplexOfIso_naturality
    {S S' T T' : ShortComplex C} (φ : S ⟶ S') (ψ : T ⟶ T')
    (e : S ≅ T) (e' : S' ≅ T') (h : φ ≫ e'.hom = e.hom ≫ ψ) :
    presentationComplexMap φ ≫ (presentationComplexOfIso e').hom =
      (presentationComplexOfIso e).hom ≫ presentationComplexMap ψ := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero =>
    change φ.τ₂ ≫ e'.hom.τ₂ = e.hom.τ₂ ≫ ψ.τ₂
    simpa only [ShortComplex.comp_τ₂] using congrArg ShortComplex.Hom.τ₂ h
  | succ n =>
    cases n with
    | zero =>
      change φ.τ₁ ≫ e'.hom.τ₁ = e.hom.τ₁ ≫ ψ.τ₁
      simpa only [ShortComplex.comp_τ₁] using congrArg ShortComplex.Hom.τ₁ h
    | succ n =>
      change (0 : (0 : C) ⟶ 0) ≫ 𝟙 _ = 𝟙 _ ≫ (0 : (0 : C) ⟶ 0)
      simp only [CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

section ProjectivePresentations

variable {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact)
  [Projective S.X₁] [Projective S.X₂] [Projective S'.X₁] [Projective S'.X₂]

/-- **Supplied projective-resolution morphism of a projective presentation map.**

For short exact presentations $S,S'$ with projective first and middle objects,
$\phi:S\to S'$ gives a morphism of their existing projective resolutions
over the base map $\phi_3$. Its chain map is the explicit two-term presentation map.

Source: derived here.
-/
def ofPresentationHom (φ : S ⟶ S') :
    ProjectiveResolution.Hom (ofPresentation S hS) (ofPresentation S' hS') φ.τ₃ where
  hom := presentationComplexMap φ
  hom_f_zero_comp_π_f_zero := by
    change φ.τ₂ ≫ (presentationAugmentation S').f 0 =
      (presentationAugmentation S).f 0 ≫ ((ChainComplex.single₀ C).map φ.τ₃).f 0
    rw [presentationAugmentation_f_zero, presentationAugmentation_f_zero]
    change φ.τ₂ ≫ S'.g = S.g ≫ φ.τ₃
    exact φ.comm₂₃

/-- **Original chain map of the supplied presentation-resolution morphism.**

For projective short exact presentations and $\phi:S\to S'$, the underlying
chain map of the supplied resolution morphism is the explicit
two-term map with components $\phi_2,\phi_1,0,\ldots$.

Source: derived here.
-/
theorem ofPresentationHom_hom (φ : S ⟶ S') :
    (ofPresentationHom hS hS' φ).hom = presentationComplexMap φ := rfl

end ProjectivePresentations

end CategoryTheory.ProjectiveResolution
