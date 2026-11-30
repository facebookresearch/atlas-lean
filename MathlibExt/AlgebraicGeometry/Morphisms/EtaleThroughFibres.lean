/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Morphisms.EtaleThroughFibresAffine

/-!
# Étaleness through the fibres

Let `S` be a scheme, `X` and `Y` schemes locally of finite presentation over `S`, and
`f : X ⟶ Y` a flat morphism over `S`. Then `f` is étale at a point `x` of `X` if and only if the
morphism of fibres `f_s : X_s ⟶ Y_s` over the image `s` of `x` is étale at `x`
(`Over.mem_etaleLocus_iff_mem_etaleLocus_fiberHom_of_locallyOfFinitePresentation`).
The same holds for any `f` over `S` that is flat and locally of finite presentation
(`mem_etaleLocus_iff_mem_etaleLocus_fiberHom`); in the first setting `f` is locally of finite
presentation by `LocallyOfFinitePresentation.of_comp`.

The proof chooses affine opens `W ∋ s` of `S`, `V ∋ f x` of `Y` over `W` and `U ∋ x` of `X` over
`V`. The étale loci of `f` and of `f_s` do not change along the open immersions
`Spec Γ(U) ⟶ X`, `Spec Γ(V) ⟶ Y` and `Spec Γ(W) ⟶ S` and the induced open immersions of fibres,
and the affine case `Spec.mem_etaleLocus_iff_mem_etaleLocus_fiberHom` concludes.

## Main results

* `Over.mem_etaleLocus_iff_mem_etaleLocus_fiberHom_of_locallyOfFinitePresentation`:
  étaleness through the fibres.
* `mem_etaleLocus_iff_mem_etaleLocus_fiberHom`: the same for `f` flat and locally of finite
  presentation.
* `LocallyOfFinitePresentation.of_comp`: `f` is locally of finite presentation when `f ≫ g` is and
  `g` is locally of finite type.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

private lemma formallyEtale_respectsIso₃ : RingHom.RespectsIso @RingHom.FormallyEtale := by
  refine RingHom.StableUnderComposition.respectsIso
    (fun _ _ _ _ _ _ f g hf hg => RingHom.FormallyEtale.comp hf hg) fun {R S} _ _ e => ?_
  let := e.toRingHom.toAlgebra
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl)

-- The étale locus does not change under composition with an open immersion of the target.
private lemma mem_etaleLocus_comp_openImmersion {X Y Z : Scheme.{u}} (g : X ⟶ Y) (e : Y ⟶ Z)
    [IsOpenImmersion e] [LocallyOfFinitePresentation g] [LocallyOfFinitePresentation (g ≫ e)]
    (x : X) : x ∈ (g ≫ e).etaleLocus ↔ x ∈ g.etaleLocus := by
  rw [Scheme.Hom.mem_etaleLocus, Scheme.Hom.mem_etaleLocus, Scheme.Hom.stalkMap_comp]
  exact formallyEtale_respectsIso₃.cancel_left_isIso (e.stalkMap (g x)) (g.stalkMap x)

private lemma etaleLocus_congr' {X Y : Scheme.{u}} {g h : X ⟶ Y} (hgh : g = h)
    [LocallyOfFinitePresentation g] [LocallyOfFinitePresentation h] :
    g.etaleLocus = h.etaleLocus := by
  subst hgh
  rfl

-- Étale loci along a commutative square of open immersions.
private lemma mem_etaleLocus_of_square {X Y X' Y' : Scheme.{u}} (g : X ⟶ Y) (g' : X' ⟶ Y')
    (a : X' ⟶ X) (b : Y' ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b]
    [LocallyOfFinitePresentation g] [LocallyOfFinitePresentation g'] (h : a ≫ g = g' ≫ b)
    (x' : X') : a x' ∈ g.etaleLocus ↔ x' ∈ g'.etaleLocus := by
  rw [← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_etaleLocus_eq, etaleLocus_congr' h]
  exact mem_etaleLocus_comp_openImmersion g' b x'

-- Points of fibres are determined by their images.
private lemma mem_etaleLocus_fiberHom_congr {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f.left] {s₁ s₂ : S} (e : s₁ = s₂) (z₁ : X.hom.fiber s₁)
    (z₂ : X.hom.fiber s₂) (hz : X.hom.fiberι s₁ z₁ = X.hom.fiberι s₂ z₂) :
    z₁ ∈ (Over.fiberHom f s₁).etaleLocus ↔ z₂ ∈ (Over.fiberHom f s₂).etaleLocus := by
  subst e
  have : z₁ = z₂ := by
    apply (X.hom.fiberHomeo s₁).injective
    apply Subtype.ext
    rw [Scheme.Hom.fiberHomeo_apply, Scheme.Hom.fiberHomeo_apply, hz]
  rw [this]

private lemma isOpenImmersion_pullbackMap {S S' : Scheme.{u}} {X : Over S} {X' : Over S'}
    (a : X'.left ⟶ X.left) (c : S' ⟶ S) (ha : X'.hom ≫ c = a ≫ X.hom) [IsOpenImmersion a]
    [IsOpenImmersion c] (s' : S') :
    IsOpenImmersion (pullback.map X'.hom (S'.fromSpecResidueField s') X.hom
      (S.fromSpecResidueField (c s')) a (Spec.map (c.residueFieldMap s')) c ha (by simp)) := by
  infer_instance

section Square

variable {S S' : Scheme.{u}} {X Y : Over S} {X' Y' : Over S'} (f : X ⟶ Y) (f' : X' ⟶ Y')
  (a : X'.left ⟶ X.left) (b : Y'.left ⟶ Y.left) (c : S' ⟶ S)
  (ha : X'.hom ≫ c = a ≫ X.hom) (hb : Y'.hom ≫ c = b ≫ Y.hom)

-- The map of fibres `X'_{s'} ⟶ X_{c s'}` along `a` and `c`.
private abbrev fiberAlong (s' : S') :
    X'.hom.fiber s' ⟶ X.hom.fiber (c s') :=
  pullback.map X'.hom (S'.fromSpecResidueField s') X.hom (S.fromSpecResidueField (c s')) a
    (Spec.map (c.residueFieldMap s')) c ha (by simp)

private lemma fiberAlong_fiberι (s' : S') :
    fiberAlong a c ha s' ≫ X.hom.fiberι (c s') = X'.hom.fiberι s' ≫ a :=
  pullback.lift_fst _ _ _

private lemma fiberAlong_fiberToSpecResidueField (s' : S') :
    fiberAlong a c ha s' ≫ X.hom.fiberToSpecResidueField (c s') =
      X'.hom.fiberToSpecResidueField s' ≫ Spec.map (c.residueFieldMap s') :=
  pullback.lift_snd _ _ _

private lemma fiberHom_fiberToSpecResidueField' {T : Scheme.{u}} {P Q : Over T} (g : P ⟶ Q)
    (t : T) : Over.fiberHom g t ≫ Q.hom.fiberToSpecResidueField t =
      P.hom.fiberToSpecResidueField t :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

private lemma fiberι_fiberAlong (s' : S') (z' : X'.hom.fiber s') :
    X.hom.fiberι (c s') (fiberAlong a c ha s' z') = a (X'.hom.fiberι s' z') :=
  congrArg (fun φ : X'.hom.fiber s' ⟶ X.left => φ z') (fiberAlong_fiberι a c ha s')

private lemma fiberAlong_fiberHom (hf : a ≫ f.left = f'.left ≫ b) (s' : S') :
    fiberAlong a c ha s' ≫ Over.fiberHom f (c s') =
      Over.fiberHom f' s' ≫ fiberAlong b c hb s' := by
  apply pullback.hom_ext
  · change _ ≫ Y.hom.fiberι (c s') = _ ≫ Y.hom.fiberι (c s')
    rw [Category.assoc, Category.assoc, (Over.isPullback_fiberHom f (c s')).w,
      fiberAlong_fiberι, ← Category.assoc, fiberAlong_fiberι, Category.assoc, hf]
    exact ((reassoc_of% (Over.isPullback_fiberHom f' s').w) b).symm
  · change _ ≫ Y.hom.fiberToSpecResidueField (c s') = _ ≫ Y.hom.fiberToSpecResidueField (c s')
    rw [Category.assoc, Category.assoc, fiberHom_fiberToSpecResidueField',
      fiberAlong_fiberToSpecResidueField, fiberAlong_fiberToSpecResidueField, ← Category.assoc,
      fiberHom_fiberToSpecResidueField']


-- Étale loci of fibre maps along a commutative square of open immersions over an open immersion
-- of the bases.
include ha hb in
private lemma mem_etaleLocus_fiberAlong [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c]
    [LocallyOfFinitePresentation f.left] [LocallyOfFinitePresentation f'.left]
    (hf : a ≫ f.left = f'.left ≫ b) (s' : S') (z' : X'.hom.fiber s') :
    fiberAlong a c ha s' z' ∈ (Over.fiberHom f (c s')).etaleLocus ↔
      z' ∈ (Over.fiberHom f' s').etaleLocus := by
  have : IsOpenImmersion (fiberAlong a c ha s') := isOpenImmersion_pullbackMap a c ha s'
  have : IsOpenImmersion (fiberAlong b c hb s') := isOpenImmersion_pullbackMap b c hb s'
  exact mem_etaleLocus_of_square _ _ _ _ (fiberAlong_fiberHom f f' a b c ha hb hf s') z'

end Square

-- Étaleness through the fibres, for `f : X ⟶ Y` over `S` flat and locally of finite presentation:
-- `f` is étale at a point `x` of `X` if and only if, for the image `s` of `x` in `S`, the morphism
-- of fibres `f_s : X_s ⟶ Y_s` is étale at `x`. The page form, with `X` and `Y` locally of finite
-- presentation over `S`, is
-- `Over.mem_etaleLocus_iff_mem_etaleLocus_fiberHom_of_locallyOfFinitePresentation`.
theorem mem_etaleLocus_iff_mem_etaleLocus_fiberHom {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [Flat f.left] [LocallyOfFinitePresentation f.left] (x : X.left) :
    x ∈ f.left.etaleLocus ↔ X.hom.asFiber x ∈ (Over.fiberHom f (X.hom x)).etaleLocus := by
  -- affine opens `W ∋ s`, `V ∋ f x` over `W` and `U ∋ x` over `V`
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (X.hom x)) isOpen_univ
  have hyW : f.left x ∈ Y.hom ⁻¹ᵁ W := by
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, Over.w f]
    exact hxW
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    Y.left.isBasis_affineOpens.exists_subset_of_mem_open hyW (Y.hom ⁻¹ᵁ W).2
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f.left ⁻¹ᵁ V from hxV)
      (f.left ⁻¹ᵁ V).2
  have hUW : U ≤ X.hom ⁻¹ᵁ W := fun u hu => by
    have h : (f.left ≫ Y.hom) u ∈ W := hVW (hUV hu)
    rw [Over.w f] at h
    exact h
  -- the rings of the charts, as algebras
  let := (Y.hom.appLE W V hVW).hom.toAlgebra
  let := (f.left.appLE V U hUV).hom.toAlgebra
  let := (X.hom.appLE W U hUW).hom.toAlgebra
  have key : ∀ (g : X.left ⟶ S) (hg : f.left ≫ Y.hom = g) (e : U ≤ g ⁻¹ᵁ W),
      g.appLE W U e = Y.hom.appLE W V hVW ≫ f.left.appLE V U hUV := by
    rintro g rfl e
    exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  have : IsScalarTower Γ(S, W) Γ(Y.left, V) Γ(X.left, U) := IsScalarTower.of_algebraMap_eq' (by
    change (X.hom.appLE W U hUW).hom = _
    rw [key X.hom (Over.w f) hUW]
    rfl)
  have : Module.Flat Γ(Y.left, V) Γ(X.left, U) :=
    RingHom.flat_algebraMap_iff.mp (f.left.flat_appLE hV hU hUV)
  have : Algebra.FinitePresentation Γ(Y.left, V) Γ(X.left, U) :=
    f.left.finitePresentation_appLE hV hU hUV
  have hAB : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y.left, V) Γ(X.left, U)))) :=
    HasRingHomProperty.Spec_iff.mpr (f.left.finitePresentation_appLE hV hU hUV)
  -- the affine model of `f` over `Spec Γ(S, W)`, and the charts
  let X' : Over (Spec (.of Γ(S, W))) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W) Γ(X.left, U))))
  let Y' : Over (Spec (.of Γ(S, W))) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W) Γ(Y.left, V))))
  let f' : X' ⟶ Y' :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y.left, V) Γ(X.left, U))))
    (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])
  have : LocallyOfFinitePresentation f'.left := hAB
  have := hU.isOpenImmersion_fromSpec
  have := hV.isOpenImmersion_fromSpec
  have := hW.isOpenImmersion_fromSpec
  have ha : X'.hom ≫ hW.fromSpec = hU.fromSpec ≫ X.hom :=
    IsAffineOpen.SpecMap_appLE_fromSpec X.hom hW hU hUW
  have hb : Y'.hom ≫ hW.fromSpec = hV.fromSpec ≫ Y.hom :=
    IsAffineOpen.SpecMap_appLE_fromSpec Y.hom hW hV hVW
  have hf : hU.fromSpec ≫ f.left = f'.left ≫ hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f.left hV hU hUV).symm
  -- the point `x` comes from the chart
  obtain ⟨x', rfl⟩ : ∃ x', hU.fromSpec x' = x := ⟨_, hU.fromSpec_primeIdealOf ⟨x, hxU⟩⟩
  have e : hW.fromSpec (X'.hom x') = X.hom (hU.fromSpec x') :=
    congrArg (fun φ : X'.left ⟶ S => φ x') ha
  have hz : X.hom.fiberι _ (fiberAlong hU.fromSpec hW.fromSpec ha (X'.hom x') (X'.hom.asFiber x')) =
      X.hom.fiberι _ (X.hom.asFiber (hU.fromSpec x')) := by
    rw [fiberι_fiberAlong, Scheme.Hom.fiberι_asFiber, Scheme.Hom.fiberι_asFiber]
  exact (mem_etaleLocus_of_square f.left f'.left hU.fromSpec hV.fromSpec hf x').trans
    ((Spec.mem_etaleLocus_iff_mem_etaleLocus_fiberHom Γ(S, W) Γ(Y.left, V) Γ(X.left, U) x').trans
      ((mem_etaleLocus_fiberAlong f f' hU.fromSpec hV.fromSpec hW.fromSpec ha hb hf (X'.hom x')
        (X'.hom.asFiber x')).symm.trans (mem_etaleLocus_fiberHom_congr f e _ _ hz)))


-- A morphism `f : X ⟶ Y` is locally of finite presentation when `f ≫ g` is locally of finite
-- presentation and `g` is locally of finite type (the scheme form of Mathlib's
-- `RingHom.FinitePresentation.of_comp_finiteType`, checked on affine charts).
theorem LocallyOfFinitePresentation.of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  have hQ : RingHom.StableUnderCompositionWithLocalizationAwaySource
      @RingHom.FinitePresentation := by
    intro R S T _ _ _ _ r _ φ hφ
    exact hφ.comp (RingHom.finitePresentation_holdsForLocalizationAway _ r)
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation) hQ]
  intro x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (f x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show f x ∈ g ⁻¹ᵁ W from hxW) (g ⁻¹ᵁ W).2
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V from hxV) (f ⁻¹ᵁ V).2
  refine ⟨⟨V, hV⟩, ⟨U, hU⟩, hxU, hUV, ?_⟩
  have h := (f ≫ g).finitePresentation_appLE hW hU (fun u hu => hVW (hUV hu))
  rw [← Scheme.Hom.appLE_comp_appLE f g W V U hVW hUV, CommRingCat.hom_comp] at h
  exact RingHom.FinitePresentation.of_comp_finiteType _ h (g.finiteType_appLE hW hV hVW)

-- A morphism over `S` between schemes locally of finite presentation over `S` is locally of finite
-- presentation.
instance Over.locallyOfFinitePresentation_left {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [LocallyOfFinitePresentation X.hom] [LocallyOfFinitePresentation Y.hom] :
    LocallyOfFinitePresentation f.left := by
  have : LocallyOfFinitePresentation (f.left ≫ Y.hom) := by
    rw [Over.w]
    infer_instance
  exact LocallyOfFinitePresentation.of_comp f.left Y.hom

/-- **Étaleness through the fibres.** Let `S` be a scheme, `X` and `Y` schemes locally of finite
presentation over `S`, and `f : X ⟶ Y` a morphism over `S` that is flat. Then `f` is étale at a
point `x` of `X` if and only if, for the image `s` of `x` in `S`, the morphism of fibres
`f_s : X_s ⟶ Y_s` is étale at `x`. -/
theorem Over.mem_etaleLocus_iff_mem_etaleLocus_fiberHom_of_locallyOfFinitePresentation
    {S : Scheme.{u}} {X Y : Over S} [LocallyOfFinitePresentation X.hom]
    [LocallyOfFinitePresentation Y.hom] (f : X ⟶ Y) [Flat f.left] (x : X.left) :
    x ∈ f.left.etaleLocus ↔ X.hom.asFiber x ∈ (Over.fiberHom f (X.hom x)).etaleLocus :=
  mem_etaleLocus_iff_mem_etaleLocus_fiberHom f x

end AlgebraicGeometry
