/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
public import MathlibExt.CategoryTheory.Adjunction.CanonicalPullbackSquareCoherence
public import MathlibExt.CategoryTheory.Adjunction.PushoutPullbackFunctor
public import MathlibExt.CategoryTheory.Limits.Shapes.RelativeWalkingSpan

/-!
# Disk and jet functors of a span

Let `D : RelativeWalkingSpan X` be a span `X ← D.carrier → X` in an arbitrary category, with
anchors `D.source` and `D.target`.

* With a chosen pullback functor along `D.source`, `D.diskBundle` is
  `ChosenPullbacksAlong.pullback D.source ⋙ Over.map D.target : Over X ⥤ Over X`.
* If moreover `D.source` has a pushforward and `D.target` a chosen pullback functor,
  `D.jetBundle` is `ChosenPullbacksAlong.pullback D.target ⋙ ExponentiableMorphism.pushforward
  D.source`, and `D.diskJetAdjunction : D.diskBundle ⊣ D.jetBundle` composes
  `pullback D.source ⊣ pushforward D.source` with `Over.map D.target ⊣ pullback D.target`.
* A morphism `f : D ⟶ E` of spans over `X` induces `Hom.diskMap f : D.diskBundle ⟶ E.diskBundle`,
  acting on pullbacks by the identity of the parameter and by `f.carrierMap` on the carrier;
  it is functorial in `f`, and an isomorphism `e : D ≅ E` gives
  `diskIso e : D.diskBundle ≅ E.diskBundle`. Conjugation gives
  `Hom.jetMap f : E.jetBundle ⟶ D.jetBundle`, contravariantly functorial in `f`; uncurrying
  `j ≫ (Hom.jetMap f).app _` is precomposition with `(Hom.diskMap f).app _`. An isomorphism
  `e : D ≅ E` gives `jetIso e : E.jetBundle ≅ D.jetBundle`. Every span carries its own chosen
  pullbacks and pushforward, so these maps also compare different choices for one span. A
  diagonal section `r : D.Reflexive` is the morphism `reflexiveEquivHom D r : refl X ⟶ D`, to
  which both constructions apply.
* For a section `σ : Over.mk (𝟙 X) ⟶ G`, `D.sectionTranspose σ S : S ⟶ D.jetBundle.obj G` is
  the transpose of `Over.mkIdTerminal.from (D.diskBundle.obj S) ≫ σ`. It is natural in `S` and
  in `G`, and `Hom.jetMap f` carries the transpose for `E` to the one for `D`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.RelativeWalkingSpan

universe v u

variable {C : Type u} [Category.{v} C] {X : C}

section Disk

/-- For `D : RelativeWalkingSpan X` with a chosen pullback functor along `D.source`, the
endofunctor `ChosenPullbacksAlong.pullback D.source ⋙ Over.map D.target` of `Over X`: it pulls
`S` back along `D.source` and views the result over `X` by its second projection followed by
`D.target`. -/
abbrev diskBundle (D : RelativeWalkingSpan X) [ChosenPullbacksAlong D.source] :
    Over X ⥤ Over X :=
  ChosenPullbacksAlong.pullback D.source ⋙ Over.map D.target

variable {D E F : RelativeWalkingSpan X}

/-- For `f : D ⟶ E` in `RelativeWalkingSpan X` and chosen pullback functors along `D.source` and
`E.source`, the natural transformation `D.diskBundle ⟶ E.diskBundle` whose component at
`S : Over X` has underlying morphism
`ChosenPullbacksAlong.pullbackMap S.hom E.source S.hom D.source (𝟙 S.left) f.carrierMap (𝟙 X)`. -/
def Hom.diskMap (f : D ⟶ E) [ChosenPullbacksAlong D.source] [ChosenPullbacksAlong E.source] :
    D.diskBundle ⟶ E.diskBundle where
  app S := Over.homMk
    (ChosenPullbacksAlong.pullbackMap S.hom E.source S.hom D.source (𝟙 S.left) f.carrierMap
      (𝟙 X) (by simp) (by simp))
    ((ChosenPullbacksAlong.pullbackMap_snd_assoc _ _ E.target).trans
      (by rw [f.target_comm]; rfl))
  naturality S T a := by
    have hD : ((D.diskBundle).map a).left ≫ ChosenPullbacksAlong.fst T.hom D.source =
        ChosenPullbacksAlong.fst S.hom D.source ≫ a.left :=
      DependentBeckChevalley.chosenPullbackMap_fst D.source a
    have hE : ((E.diskBundle).map a).left ≫ ChosenPullbacksAlong.fst T.hom E.source =
        ChosenPullbacksAlong.fst S.hom E.source ≫ a.left :=
      DependentBeckChevalley.chosenPullbackMap_fst E.source a
    have sD : ((D.diskBundle).map a).left ≫ ChosenPullbacksAlong.snd T.hom D.source =
        ChosenPullbacksAlong.snd S.hom D.source :=
      Over.w ((ChosenPullbacksAlong.pullback D.source).map a)
    have sE : ((E.diskBundle).map a).left ≫ ChosenPullbacksAlong.snd T.hom E.source =
        ChosenPullbacksAlong.snd S.hom E.source :=
      Over.w ((ChosenPullbacksAlong.pullback E.source).map a)
    apply Over.OverMorphism.ext
    apply ChosenPullbacksAlong.hom_ext T.hom E.source
    · simp only [Over.comp_left, Over.homMk_left, Category.assoc,
        ChosenPullbacksAlong.pullbackMap_fst, Category.comp_id, hE]
      rw [← Category.assoc, hD]
      simp
    · simp only [Over.comp_left, Over.homMk_left, Category.assoc,
        ChosenPullbacksAlong.pullbackMap_snd, sE]
      rw [← Category.assoc, sD]

variable [ChosenPullbacksAlong D.source] [ChosenPullbacksAlong E.source]

/-- For `f : D ⟶ E` and `S : Over X`, the component of `Hom.diskMap f` preserves the projection
to the parameter: `((Hom.diskMap f).app S).left ≫ ChosenPullbacksAlong.fst S.hom E.source =
ChosenPullbacksAlong.fst S.hom D.source`. -/
@[reassoc (attr := simp)]
theorem Hom.diskMap_app_left_fst (f : D ⟶ E) (S : Over X) :
    ((Hom.diskMap f).app S).left ≫ ChosenPullbacksAlong.fst S.hom E.source =
      ChosenPullbacksAlong.fst S.hom D.source := by
  simp [Hom.diskMap]

/-- For `f : D ⟶ E` and `S : Over X`, the component of `Hom.diskMap f` acts by `f.carrierMap` on
the projection to the carrier: `((Hom.diskMap f).app S).left ≫
ChosenPullbacksAlong.snd S.hom E.source = ChosenPullbacksAlong.snd S.hom D.source ≫
f.carrierMap`. -/
@[reassoc (attr := simp)]
theorem Hom.diskMap_app_left_snd (f : D ⟶ E) (S : Over X) :
    ((Hom.diskMap f).app S).left ≫ ChosenPullbacksAlong.snd S.hom E.source =
      ChosenPullbacksAlong.snd S.hom D.source ≫ f.carrierMap := by
  simp [Hom.diskMap]

/-- The identity morphism of `D` induces the identity of `D.diskBundle`:
`Hom.diskMap (𝟙 D) = 𝟙 D.diskBundle`. -/
@[simp]
theorem Hom.diskMap_id : Hom.diskMap (𝟙 D) = 𝟙 D.diskBundle := by
  ext S
  apply ChosenPullbacksAlong.hom_ext S.hom D.source <;> simp

/-- For `f : D ⟶ E` and `g : E ⟶ F`, `Hom.diskMap (f ≫ g) = Hom.diskMap f ≫ Hom.diskMap g`. -/
theorem Hom.diskMap_comp [ChosenPullbacksAlong F.source] (f : D ⟶ E) (g : E ⟶ F) :
    Hom.diskMap (f ≫ g) = Hom.diskMap f ≫ Hom.diskMap g := by
  ext S
  apply ChosenPullbacksAlong.hom_ext S.hom F.source <;> simp

/-- For an isomorphism `e : D ≅ E` of spans over `X`, the isomorphism
`D.diskBundle ≅ E.diskBundle` with forward map `Hom.diskMap e.hom` and inverse
`Hom.diskMap e.inv`. -/
@[simps]
def diskIso (e : D ≅ E) : D.diskBundle ≅ E.diskBundle where
  hom := Hom.diskMap e.hom
  inv := Hom.diskMap e.inv
  hom_inv_id := by rw [← Hom.diskMap_comp, e.hom_inv_id, Hom.diskMap_id]
  inv_hom_id := by rw [← Hom.diskMap_comp, e.inv_hom_id, Hom.diskMap_id]

end Disk

section Jet

/-- For `D : RelativeWalkingSpan X` with chosen pullback functors along both anchors and a
pushforward along `D.source`, the endofunctor
`ChosenPullbacksAlong.pullback D.target ⋙ ExponentiableMorphism.pushforward D.source` of
`Over X`. -/
abbrev jetBundle (D : RelativeWalkingSpan X) [ChosenPullbacksAlong D.source]
    [ExponentiableMorphism D.source] [ChosenPullbacksAlong D.target] : Over X ⥤ Over X :=
  ChosenPullbacksAlong.pullback D.target ⋙ ExponentiableMorphism.pushforward D.source

/-- The adjunction `D.diskBundle ⊣ D.jetBundle`, the composite
`(ExponentiableMorphism.pullbackPushforwardAdj D.source).comp
(ChosenPullbacksAlong.mapPullbackAdj D.target)`. -/
def diskJetAdjunction (D : RelativeWalkingSpan X) [ChosenPullbacksAlong D.source]
    [ExponentiableMorphism D.source] [ChosenPullbacksAlong D.target] :
    D.diskBundle ⊣ D.jetBundle :=
  (ExponentiableMorphism.pullbackPushforwardAdj D.source).comp
    (ChosenPullbacksAlong.mapPullbackAdj D.target)

variable {D E F : RelativeWalkingSpan X}
variable [ChosenPullbacksAlong D.source] [ExponentiableMorphism D.source]
  [ChosenPullbacksAlong D.target]
variable [ChosenPullbacksAlong E.source] [ExponentiableMorphism E.source]
  [ChosenPullbacksAlong E.target]

/-- For `f : D ⟶ E`, the natural transformation `E.jetBundle ⟶ D.jetBundle`
`conjugateEquiv E.diskJetAdjunction D.diskJetAdjunction (Hom.diskMap f)`. -/
def Hom.jetMap (f : D ⟶ E) : E.jetBundle ⟶ D.jetBundle :=
  conjugateEquiv E.diskJetAdjunction D.diskJetAdjunction (Hom.diskMap f)

/-- Uncurrying after `Hom.jetMap f` is precomposition with `Hom.diskMap f`: for
`j : S ⟶ E.jetBundle.obj G`,
`(D.diskJetAdjunction.homEquiv S G).symm (j ≫ (Hom.jetMap f).app G) =
(Hom.diskMap f).app S ≫ (E.diskJetAdjunction.homEquiv S G).symm j`. -/
theorem Hom.jetMap_uncurry (f : D ⟶ E) {S G : Over X} (j : S ⟶ E.jetBundle.obj G) :
    (D.diskJetAdjunction.homEquiv S G).symm (j ≫ (Hom.jetMap f).app G) =
      (Hom.diskMap f).app S ≫ (E.diskJetAdjunction.homEquiv S G).symm j := by
  rw [Equiv.symm_apply_eq, Hom.jetMap, Adjunction.homEquiv_conjugate, Equiv.apply_symm_apply]

omit [ChosenPullbacksAlong E.source] [ExponentiableMorphism E.source]
  [ChosenPullbacksAlong E.target] in
/-- The identity morphism of `D` induces the identity of `D.jetBundle`:
`Hom.jetMap (𝟙 D) = 𝟙 D.jetBundle`. -/
@[simp]
theorem Hom.jetMap_id : Hom.jetMap (𝟙 D) = 𝟙 D.jetBundle := by
  rw [Hom.jetMap, Hom.diskMap_id, conjugateEquiv_id]

/-- For `f : D ⟶ E` and `g : E ⟶ F`, `Hom.jetMap (f ≫ g) = Hom.jetMap g ≫ Hom.jetMap f`. -/
theorem Hom.jetMap_comp [ChosenPullbacksAlong F.source] [ExponentiableMorphism F.source]
    [ChosenPullbacksAlong F.target] (f : D ⟶ E) (g : E ⟶ F) :
    Hom.jetMap (f ≫ g) = Hom.jetMap g ≫ Hom.jetMap f := by
  rw [Hom.jetMap, Hom.jetMap, Hom.jetMap, conjugateEquiv_comp, Hom.diskMap_comp]

/-- For an isomorphism `e : D ≅ E` of spans over `X`, the isomorphism
`E.jetBundle ≅ D.jetBundle`
`conjugateIsoEquiv E.diskJetAdjunction D.diskJetAdjunction (diskIso e)`, with forward map
`Hom.jetMap e.hom` and inverse `Hom.jetMap e.inv`. -/
def jetIso (e : D ≅ E) : E.jetBundle ≅ D.jetBundle :=
  conjugateIsoEquiv E.diskJetAdjunction D.diskJetAdjunction (diskIso e)

/-- The forward map of `jetIso e` is `Hom.jetMap e.hom`. -/
@[simp]
theorem jetIso_hom (e : D ≅ E) : (jetIso e).hom = Hom.jetMap e.hom :=
  rfl

/-- The inverse of `jetIso e` is `Hom.jetMap e.inv`. -/
@[simp]
theorem jetIso_inv (e : D ≅ E) : (jetIso e).inv = Hom.jetMap e.inv :=
  rfl

/-! ## Transposes of sections -/

/-- For a section `σ : Over.mk (𝟙 X) ⟶ G` and `S : Over X`, the morphism
`S ⟶ D.jetBundle.obj G` transposing
`Over.mkIdTerminal.from (D.diskBundle.obj S) ≫ σ : D.diskBundle.obj S ⟶ G` along
`D.diskJetAdjunction`. -/
def sectionTranspose (D : RelativeWalkingSpan X) [ChosenPullbacksAlong D.source]
    [ExponentiableMorphism D.source] [ChosenPullbacksAlong D.target] {G : Over X}
    (σ : Over.mk (𝟙 X) ⟶ G) (S : Over X) : S ⟶ D.jetBundle.obj G :=
  D.diskJetAdjunction.homEquiv S G (Over.mkIdTerminal.from (D.diskBundle.obj S) ≫ σ)

omit [ChosenPullbacksAlong E.source] [ExponentiableMorphism E.source]
  [ChosenPullbacksAlong E.target] in
/-- Uncurrying `D.sectionTranspose σ S` gives
`Over.mkIdTerminal.from (D.diskBundle.obj S) ≫ σ`. -/
@[simp]
theorem homEquiv_symm_sectionTranspose {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (S : Over X) :
    (D.diskJetAdjunction.homEquiv S G).symm (D.sectionTranspose σ S) =
      Over.mkIdTerminal.from (D.diskBundle.obj S) ≫ σ :=
  Equiv.symm_apply_apply _ _

omit [ChosenPullbacksAlong E.source] [ExponentiableMorphism E.source]
  [ChosenPullbacksAlong E.target] in
/-- The section transpose is natural in the parameter: for `a : T ⟶ S`,
`a ≫ D.sectionTranspose σ S = D.sectionTranspose σ T`. -/
@[reassoc (attr := simp)]
theorem sectionTranspose_naturality {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) {S T : Over X}
    (a : T ⟶ S) : a ≫ D.sectionTranspose σ S = D.sectionTranspose σ T := by
  rw [sectionTranspose, sectionTranspose, ← Adjunction.homEquiv_naturality_left,
    ← Category.assoc, Over.mkIdTerminal.hom_ext (D.diskBundle.map a ≫ Over.mkIdTerminal.from _)
      (Over.mkIdTerminal.from _)]

omit [ChosenPullbacksAlong E.source] [ExponentiableMorphism E.source]
  [ChosenPullbacksAlong E.target] in
/-- The section transpose is natural in the target: for `g : G ⟶ G'`,
`D.sectionTranspose (σ ≫ g) S = D.sectionTranspose σ S ≫ D.jetBundle.map g`. -/
theorem sectionTranspose_comp {G G' : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (g : G ⟶ G')
    (S : Over X) : D.sectionTranspose (σ ≫ g) S = D.sectionTranspose σ S ≫ D.jetBundle.map g := by
  rw [sectionTranspose, sectionTranspose, ← Adjunction.homEquiv_naturality_right,
    Category.assoc]

/-- For `f : D ⟶ E`, `Hom.jetMap f` carries the section transpose for `E` to the one for `D`:
`E.sectionTranspose σ S ≫ (Hom.jetMap f).app G = D.sectionTranspose σ S`. -/
@[reassoc (attr := simp)]
theorem Hom.sectionTranspose_jetMap (f : D ⟶ E) {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G)
    (S : Over X) : E.sectionTranspose σ S ≫ (Hom.jetMap f).app G = D.sectionTranspose σ S := by
  apply (D.diskJetAdjunction.homEquiv S G).symm.injective
  rw [Hom.jetMap_uncurry, homEquiv_symm_sectionTranspose, homEquiv_symm_sectionTranspose,
    ← Category.assoc, Over.mkIdTerminal.hom_ext ((Hom.diskMap f).app S ≫ Over.mkIdTerminal.from _)
      (Over.mkIdTerminal.from _)]

end Jet

end CategoryTheory.RelativeWalkingSpan
