/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpreadOutFromStalk

/-!
# Tests for spreading out morphisms from a local ring
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SpreadOutFromStalk

open CategoryTheory Limits _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

universe u

/-- For `g : X ⟶ S` quasi-compact and quasi-separated, an `S`-morphism `a` from
`Spec 𝒪_{S,s} ×_S X` to a scheme locally of finite presentation over `S` is the restriction of an
`S`-morphism from `W ×_S X`, for some affine open neighbourhood `W` of `s`. -/
example {S X Y : Scheme.{u}} (s : S) (g : X ⟶ S) (h : Y ⟶ S) [QuasiCompact g] [QuasiSeparated g]
    [LocallyOfFinitePresentation h] (a : pullback (S.fromSpecStalk s) g ⟶ Y)
    (ha : a ≫ h = pullback.snd _ _ ≫ g) :
    ∃ (W : AffineOpenNhds S s) (φ : pullback W.1.ι g ⟶ Y),
      pullback.map (S.fromSpecStalk s) g W.1.ι g (W.1.fromSpecStalkOfMem s W.2.2) (𝟙 X) (𝟙 S)
        (by simp) (by simp) ≫ φ = a := by
  obtain ⟨W, φ, hφ, -⟩ := exists_pullback_specStalkCone_π_comp_eq a ha
  exact ⟨W, φ, hφ⟩

/-- Over `X = S` itself, for `h : Y ⟶ S` locally of finite type, two sections of `Y` over an affine
neighbourhood `W` of `s` that agree on `Spec 𝒪_{S,s}` agree on a smaller affine neighbourhood. -/
example {S Y : Scheme.{u}} (s : S) (h : Y ⟶ S) [LocallyOfFiniteType h] {W : AffineOpenNhds S s}
    (a b : pullback W.1.ι (𝟙 S) ⟶ Y) (ha : a ≫ h = pullback.snd _ _ ≫ 𝟙 S)
    (hb : b ≫ h = pullback.snd _ _ ≫ 𝟙 S)
    (hab : pullback.map (S.fromSpecStalk s) (𝟙 S) W.1.ι (𝟙 S) (W.1.fromSpecStalkOfMem s W.2.2)
      (𝟙 S) (𝟙 S) (by simp) (by simp) ≫ a = pullback.map (S.fromSpecStalk s) (𝟙 S) W.1.ι (𝟙 S)
      (W.1.fromSpecStalkOfMem s W.2.2) (𝟙 S) (𝟙 S) (by simp) (by simp) ≫ b) :
    ∃ (W' : AffineOpenNhds S s) (hW : W'.1 ≤ W.1),
      pullback.map W'.1.ι (𝟙 S) W.1.ι (𝟙 S) (S.homOfLE hW) (𝟙 S) (𝟙 S) (by simp) (by simp) ≫ a =
        pullback.map W'.1.ι (𝟙 S) W.1.ι (𝟙 S) (S.homOfLE hW) (𝟙 S) (𝟙 S) (by simp) (by simp) ≫ b :=
  exists_affineOpenNhds_map_comp_eq_comp a b ha hb hab

end MathlibExtTest.AlgebraicGeometry.SpreadOutFromStalk
