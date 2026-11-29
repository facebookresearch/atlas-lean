/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpecStalkLimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Spreading out morphisms from a local ring

Let `S` be a scheme and `s : S`, let `g : X ⟶ S` be quasi-compact and quasi-separated and
`h : Y ⟶ S` locally of finite presentation.

* `AlgebraicGeometry.Scheme.exists_pullback_specStalkCone_π_comp_eq`: every `S`-morphism
  `Spec 𝒪_{S,s} ×_S X ⟶ Y` comes from an `S`-morphism `W ×_S X ⟶ Y` for some affine open
  neighbourhood `W` of `s`;
* `AlgebraicGeometry.Scheme.exists_affineOpenNhds_map_comp_eq_comp`: two `S`-morphisms
  `W ×_S X ⟶ Y` that agree on `Spec 𝒪_{S,s} ×_S X` agree on some `W' ×_S X`, `W' ⊆ W`;
* `AlgebraicGeometry.Scheme.exists_factor_and_unique_of_specStalkCone`: both together.

`Spec 𝒪_{S,s} ×_S X` is the limit of the `W ×_S X`, a cofiltered system of quasi-compact and
quasi-separated schemes with affine transition morphisms
(`AlgebraicGeometry.Scheme.isLimit_pullback_specStalkCone`,
`AlgebraicGeometry.Scheme.isAffineHom_pullback_map`), so these are Mathlib's
`AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation` and
`AlgebraicGeometry.Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType` for this limit. This is
the Stacks project, Limits, Lemma 32.10.1 (Tag 01ZM), parts (2) and (3), applied to
`Spec 𝒪_{S,s} = lim W` as in the proof of Lemma 32.20.1 (Tag 0BPA).
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (s : S) {X Y : Scheme.{u}} (g : X ⟶ S) (h : Y ⟶ S)

/-- The base changes `W ×_S X` of the affine open neighbourhoods `W` of `s`. -/
private noncomputable abbrev pullbackAffineOpenNhdsDiagram : AffineOpenNhds S s ⥤ Scheme.{u} :=
  overAffineOpenNhdsDiagram S s ⋙ Over.pullback g ⋙ Over.forget X

/-- The base change along `g` of the cone of `Spec 𝒪_{S,s} ⟶ W`. -/
private noncomputable abbrev pullbackSpecStalkCone' : Cone (pullbackAffineOpenNhdsDiagram s g) :=
  (Over.forget X).mapCone ((Over.pullback g).mapCone (S.overSpecStalkCone s))

/-- The structure morphisms `W ×_S X ⟶ S`. -/
private noncomputable def pullbackAffineOpenNhdsToBase :
    pullbackAffineOpenNhdsDiagram s g ⟶ (Functor.const _).obj S where
  app W := pullback.snd W.1.ι g ≫ g
  naturality {W W'} f := by
    change _ ≫ pullback.snd W'.1.ι g ≫ g = (pullback.snd W.1.ι g ≫ g) ≫ 𝟙 S
    rw [Category.comp_id]
    erw [pullback.lift_snd_assoc]
    rfl

private instance (W : AffineOpenNhds S s) [QuasiCompact g] :
    CompactSpace ((pullbackAffineOpenNhdsDiagram s g).obj W) := by
  have : IsAffine W.1 := W.2.1
  change CompactSpace ↥(pullback (C := Scheme.{u}) W.1.ι g)
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst W.1.ι g)

private instance (W : AffineOpenNhds S s) [QuasiSeparated g] :
    QuasiSeparatedSpace ((pullbackAffineOpenNhdsDiagram s g).obj W) := by
  have : IsAffine W.1 := W.2.1
  change QuasiSeparatedSpace ↥(pullback (C := Scheme.{u}) W.1.ι g)
  exact (quasiSeparatedSpace_of_quasiSeparated (pullback.fst W.1.ι g))

variable {s g} in
private lemma pullbackSpecStalkCone_π_app (W : AffineOpenNhds S s) :
    (pullbackSpecStalkCone' s g).π.app W = pullback.map (S.fromSpecStalk s) g W.1.ι g
      (W.1.fromSpecStalkOfMem s W.2.2) (𝟙 X) (𝟙 S) (by simp) (by simp) := rfl

variable {s g h}

/-- **Spreading out morphisms from a local ring, existence.** Let `S` be a scheme, `s : S`,
`g : X ⟶ S` quasi-compact and quasi-separated, and `h : Y ⟶ S` locally of finite presentation. Then
every `S`-morphism `a : Spec 𝒪_{S,s} ×_S X ⟶ Y` is the base change of an `S`-morphism
`φ : W ×_S X ⟶ Y` for some affine open neighbourhood `W` of `s`: `a` is the composition of `φ` with
the base change `Spec 𝒪_{S,s} ×_S X ⟶ W ×_S X` of `Spec 𝒪_{S,s} ⟶ W`. -/
theorem exists_pullback_specStalkCone_π_comp_eq [QuasiCompact g] [QuasiSeparated g]
    [LocallyOfFinitePresentation h] (a : pullback (S.fromSpecStalk s) g ⟶ Y)
    (ha : a ≫ h = pullback.snd _ _ ≫ g) :
    ∃ (W : AffineOpenNhds S s) (φ : pullback W.1.ι g ⟶ Y),
      pullback.map (S.fromSpecStalk s) g W.1.ι g (W.1.fromSpecStalkOfMem s W.2.2) (𝟙 X) (𝟙 S)
        (by simp) (by simp) ≫ φ = a ∧ φ ≫ h = pullback.snd _ _ ≫ g := by
  obtain ⟨hc⟩ := isLimit_pullback_specStalkCone S s g
  have : ∀ {i j : AffineOpenNhds S s} (f : i ⟶ j),
      IsAffineHom ((pullbackAffineOpenNhdsDiagram s g).map f) :=
    fun f ↦ isAffineHom_pullback_map S s g f
  have hcond : (pullbackSpecStalkCone' s g).π ≫ pullbackAffineOpenNhdsToBase s g =
      (Functor.const _).map (a ≫ h) := by
    ext W
    rw [NatTrans.comp_app, Functor.const_map_app, pullbackSpecStalkCone_π_app, ha]
    exact (pullback.lift_snd_assoc _ _ _ _).trans (congrArg (· ≫ g) (Category.comp_id _))
  obtain ⟨W, φ, h1, h2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (pullbackAffineOpenNhdsDiagram s g) (pullbackAffineOpenNhdsToBase s g) h
    (pullbackSpecStalkCone' s g) hc a hcond
  exact ⟨W, φ, h1, h2⟩

/-- **Spreading out morphisms from a local ring, uniqueness.** Let `S` be a scheme, `s : S`,
`g : X ⟶ S` quasi-compact and `h : Y ⟶ S` locally of finite type, and let `W` be an affine open
neighbourhood of `s`. If two `S`-morphisms `a b : W ×_S X ⟶ Y` agree after composition with the base
change `Spec 𝒪_{S,s} ×_S X ⟶ W ×_S X` of `Spec 𝒪_{S,s} ⟶ W`, then they agree on `W' ×_S X` for
some affine open neighbourhood `W' ⊆ W` of `s`. -/
theorem exists_affineOpenNhds_map_comp_eq_comp [QuasiCompact g] [LocallyOfFiniteType h]
    {W : AffineOpenNhds S s} (a b : pullback W.1.ι g ⟶ Y) (ha : a ≫ h = pullback.snd _ _ ≫ g)
    (hb : b ≫ h = pullback.snd _ _ ≫ g)
    (hab : pullback.map (S.fromSpecStalk s) g W.1.ι g (W.1.fromSpecStalkOfMem s W.2.2) (𝟙 X)
      (𝟙 S) (by simp) (by simp) ≫ a = pullback.map (S.fromSpecStalk s) g W.1.ι g
      (W.1.fromSpecStalkOfMem s W.2.2) (𝟙 X) (𝟙 S) (by simp) (by simp) ≫ b) :
    ∃ (W' : AffineOpenNhds S s) (hW : W'.1 ≤ W.1),
      pullback.map W'.1.ι g W.1.ι g (S.homOfLE hW) (𝟙 X) (𝟙 S) (by simp) (by simp) ≫ a =
        pullback.map W'.1.ι g W.1.ι g (S.homOfLE hW) (𝟙 X) (𝟙 S) (by simp) (by simp) ≫ b := by
  obtain ⟨hc⟩ := isLimit_pullback_specStalkCone S s g
  have : ∀ {i j : AffineOpenNhds S s} (f : i ⟶ j),
      IsAffineHom ((pullbackAffineOpenNhdsDiagram s g).map f) :=
    fun f ↦ isAffineHom_pullback_map S s g f
  obtain ⟨W', f, hf⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (pullbackAffineOpenNhdsDiagram s g) (pullbackAffineOpenNhdsToBase s g) h
    (pullbackSpecStalkCone' s g) hc a b ha.symm hb.symm hab
  exact ⟨W', leOfHom f, hf⟩

/-- **Spreading out morphisms from a local ring.** Let `S` be a scheme, `s : S`, `g : X ⟶ S`
quasi-compact and quasi-separated, and `h : Y ⟶ S` locally of finite presentation. Then the
`S`-morphisms `Spec 𝒪_{S,s} ×_S X ⟶ Y` are the colimit of the `S`-morphisms `W ×_S X ⟶ Y` over the
affine open neighbourhoods `W` of `s`: every `S`-morphism from `Spec 𝒪_{S,s} ×_S X` comes from some
`W ×_S X`, and two `S`-morphisms from `W ×_S X` that agree on `Spec 𝒪_{S,s} ×_S X` agree on some
`W' ×_S X` with `W' ⊆ W`. -/
theorem exists_factor_and_unique_of_specStalkCone [QuasiCompact g] [QuasiSeparated g]
    [LocallyOfFinitePresentation h] :
    (∀ (a : pullback (S.fromSpecStalk s) g ⟶ Y), a ≫ h = pullback.snd _ _ ≫ g →
      ∃ (W : AffineOpenNhds S s) (φ : pullback W.1.ι g ⟶ Y),
        pullback.map (S.fromSpecStalk s) g W.1.ι g (W.1.fromSpecStalkOfMem s W.2.2) (𝟙 X) (𝟙 S)
          (by simp) (by simp) ≫ φ = a ∧ φ ≫ h = pullback.snd _ _ ≫ g) ∧
    (∀ {W : AffineOpenNhds S s} (a b : pullback W.1.ι g ⟶ Y), a ≫ h = pullback.snd _ _ ≫ g →
      b ≫ h = pullback.snd _ _ ≫ g →
      pullback.map (S.fromSpecStalk s) g W.1.ι g (W.1.fromSpecStalkOfMem s W.2.2) (𝟙 X) (𝟙 S)
        (by simp) (by simp) ≫ a = pullback.map (S.fromSpecStalk s) g W.1.ι g
        (W.1.fromSpecStalkOfMem s W.2.2) (𝟙 X) (𝟙 S) (by simp) (by simp) ≫ b →
      ∃ (W' : AffineOpenNhds S s) (hW : W'.1 ≤ W.1),
        pullback.map W'.1.ι g W.1.ι g (S.homOfLE hW) (𝟙 X) (𝟙 S) (by simp) (by simp) ≫ a =
          pullback.map W'.1.ι g W.1.ι g (S.homOfLE hW) (𝟙 X) (𝟙 S) (by simp) (by simp) ≫ b) :=
  ⟨fun a ha ↦ exists_pullback_specStalkCone_π_comp_eq a ha,
    fun a b ha hb hab ↦ exists_affineOpenNhds_map_comp_eq_comp a b ha hb hab⟩

end AlgebraicGeometry.Scheme
