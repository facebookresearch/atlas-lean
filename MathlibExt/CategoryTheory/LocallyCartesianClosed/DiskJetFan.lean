/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import MathlibExt.CategoryTheory.Adjunction.CanonicalPullbackSquareCoherence
public import MathlibExt.CategoryTheory.Adjunction.PushoutPullbackFunctor

/-!
# Disk and jet functors of a binary fan

Let `D : BinaryFan X X` be a binary fan `X ← D.pt → X` in an arbitrary category, with projections
`D.fst` and `D.snd`; morphisms of such fans are Mathlib's cone morphisms. The constructions below
are in the namespace `CategoryTheory.DiskJetFan`.

* With a chosen pullback functor along `D.fst`, `DiskJetFan.diskBundle D` is
  `ChosenPullbacksAlong.pullback D.fst ⋙ Over.map D.snd : Over X ⥤ Over X`.
* If moreover `D.fst` has a pushforward and `D.snd` a chosen pullback functor,
  `DiskJetFan.jetBundle D` is
  `ChosenPullbacksAlong.pullback D.snd ⋙ ExponentiableMorphism.pushforward D.fst`, and
  `DiskJetFan.diskJetAdjunction D : diskBundle D ⊣ jetBundle D` composes
  `pullback D.fst ⊣ pushforward D.fst` with `Over.map D.snd ⊣ pullback D.snd`.
* A morphism of fans `f : D ⟶ E` induces `DiskJetFan.diskMap f : diskBundle D ⟶ diskBundle E`,
  the identity on the parameter and `f.hom` on the point of the fan; it is functorial in `f`,
  and an isomorphism `e : D ≅ E` gives `DiskJetFan.diskIso e : diskBundle D ≅ diskBundle E`.
  Conjugation gives `DiskJetFan.jetMap f : jetBundle E ⟶ jetBundle D`, contravariantly
  functorial in `f`; uncurrying `j ≫ (jetMap f).app _` is precomposition with
  `(diskMap f).app _`, and `e : D ≅ E` gives `DiskJetFan.jetIso e : jetBundle E ≅ jetBundle D`.
  Every fan carries its own chosen pullbacks and pushforward, so these maps also compare
  different choices for one fan. A morphism `BinaryFan.mk (𝟙 X) (𝟙 X) ⟶ D`, a section of both
  projections, is one such morphism.
* For a section `σ : Over.mk (𝟙 X) ⟶ G`,
  `DiskJetFan.sectionTranspose D σ S : S ⟶ (jetBundle D).obj G` is the transpose of
  `Over.homMk ((diskBundle D).obj S).hom ≫ σ`, the structure map of the disk to `Over.mk (𝟙 X)`
  followed by `σ`. It is natural in `S` and in `G`, and `jetMap f` carries the transpose for `E`
  to the one for `D`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.DiskJetFan

universe v u

variable {C : Type u} [Category.{v} C] {X : C}

section Disk

/-- For `D : BinaryFan X X` with a chosen pullback functor along `D.fst`, the endofunctor
`ChosenPullbacksAlong.pullback D.fst ⋙ Over.map D.snd` of `Over X`: it pulls `S` back along
`D.fst` and views the result over `X` by its second projection followed by `D.snd`. -/
abbrev diskBundle (D : BinaryFan X X) [ChosenPullbacksAlong D.fst] : Over X ⥤ Over X :=
  ChosenPullbacksAlong.pullback D.fst ⋙ Over.map D.snd

variable {D E F : BinaryFan X X}

/-- For a morphism of fans `f : D ⟶ E` and chosen pullback functors along `D.fst` and `E.fst`,
the natural transformation `diskBundle D ⟶ diskBundle E` whose component at `S : Over X` has
underlying morphism
`ChosenPullbacksAlong.pullbackMap S.hom E.fst S.hom D.fst (𝟙 S.left) f.hom (𝟙 X)`. -/
def diskMap (f : D ⟶ E) [ChosenPullbacksAlong D.fst] [ChosenPullbacksAlong E.fst] :
    diskBundle D ⟶ diskBundle E where
  app S := Over.homMk
    (ChosenPullbacksAlong.pullbackMap S.hom E.fst S.hom D.fst (𝟙 S.left) f.hom (𝟙 X)
      (by simp) (by simp))
    ((ChosenPullbacksAlong.pullbackMap_snd_assoc _ _ E.snd).trans (by simp; rfl))
  naturality S T a := by
    have hD : ((diskBundle D).map a).left ≫ ChosenPullbacksAlong.fst T.hom D.fst =
        ChosenPullbacksAlong.fst S.hom D.fst ≫ a.left :=
      DependentBeckChevalley.chosenPullbackMap_fst D.fst a
    have hE : ((diskBundle E).map a).left ≫ ChosenPullbacksAlong.fst T.hom E.fst =
        ChosenPullbacksAlong.fst S.hom E.fst ≫ a.left :=
      DependentBeckChevalley.chosenPullbackMap_fst E.fst a
    have sD : ((diskBundle D).map a).left ≫ ChosenPullbacksAlong.snd T.hom D.fst =
        ChosenPullbacksAlong.snd S.hom D.fst :=
      Over.w ((ChosenPullbacksAlong.pullback D.fst).map a)
    have sE : ((diskBundle E).map a).left ≫ ChosenPullbacksAlong.snd T.hom E.fst =
        ChosenPullbacksAlong.snd S.hom E.fst :=
      Over.w ((ChosenPullbacksAlong.pullback E.fst).map a)
    apply Over.OverMorphism.ext
    apply ChosenPullbacksAlong.hom_ext T.hom E.fst
    · simp only [Over.comp_left, Over.homMk_left, Category.assoc,
        ChosenPullbacksAlong.pullbackMap_fst, Category.comp_id, hE]
      rw [← Category.assoc, hD]
      simp
    · simp only [Over.comp_left, Over.homMk_left, Category.assoc,
        ChosenPullbacksAlong.pullbackMap_snd, sE]
      rw [← Category.assoc, sD]

variable [ChosenPullbacksAlong D.fst] [ChosenPullbacksAlong E.fst]

/-- For `f : D ⟶ E` and `S : Over X`, the component of `diskMap f` preserves the projection to
the parameter: `((diskMap f).app S).left ≫ ChosenPullbacksAlong.fst S.hom E.fst =
ChosenPullbacksAlong.fst S.hom D.fst`. -/
@[reassoc (attr := simp)]
theorem diskMap_app_left_fst (f : D ⟶ E) (S : Over X) :
    ((diskMap f).app S).left ≫ ChosenPullbacksAlong.fst S.hom E.fst =
      ChosenPullbacksAlong.fst S.hom D.fst := by
  simp [diskMap]

/-- For `f : D ⟶ E` and `S : Over X`, the component of `diskMap f` acts by `f.hom` on the
projection to the point of the fan: `((diskMap f).app S).left ≫
ChosenPullbacksAlong.snd S.hom E.fst = ChosenPullbacksAlong.snd S.hom D.fst ≫ f.hom`. -/
@[reassoc (attr := simp)]
theorem diskMap_app_left_snd (f : D ⟶ E) (S : Over X) :
    ((diskMap f).app S).left ≫ ChosenPullbacksAlong.snd S.hom E.fst =
      ChosenPullbacksAlong.snd S.hom D.fst ≫ f.hom := by
  simp [diskMap]

/-- The identity morphism of `D` induces the identity of `diskBundle D`:
`diskMap (𝟙 D) = 𝟙 (diskBundle D)`. -/
@[simp]
theorem diskMap_id : diskMap (𝟙 D) = 𝟙 (diskBundle D) := by
  ext S
  apply ChosenPullbacksAlong.hom_ext S.hom D.fst <;> simp

/-- For `f : D ⟶ E` and `g : E ⟶ F`, `diskMap (f ≫ g) = diskMap f ≫ diskMap g`. -/
theorem diskMap_comp [ChosenPullbacksAlong F.fst] (f : D ⟶ E) (g : E ⟶ F) :
    diskMap (f ≫ g) = diskMap f ≫ diskMap g := by
  ext S
  apply ChosenPullbacksAlong.hom_ext S.hom F.fst <;> simp

/-- For an isomorphism of fans `e : D ≅ E`, the isomorphism `diskBundle D ≅ diskBundle E` with
forward map `diskMap e.hom` and inverse `diskMap e.inv`. -/
@[simps]
def diskIso (e : D ≅ E) : diskBundle D ≅ diskBundle E where
  hom := diskMap e.hom
  inv := diskMap e.inv
  hom_inv_id := by rw [← diskMap_comp, e.hom_inv_id, diskMap_id]
  inv_hom_id := by rw [← diskMap_comp, e.inv_hom_id, diskMap_id]

end Disk

section Jet

/-- For `D : BinaryFan X X` with chosen pullback functors along both projections and a
pushforward along `D.fst`, the endofunctor
`ChosenPullbacksAlong.pullback D.snd ⋙ ExponentiableMorphism.pushforward D.fst` of `Over X`. -/
abbrev jetBundle (D : BinaryFan X X) [ChosenPullbacksAlong D.fst] [ExponentiableMorphism D.fst]
    [ChosenPullbacksAlong D.snd] : Over X ⥤ Over X :=
  ChosenPullbacksAlong.pullback D.snd ⋙ ExponentiableMorphism.pushforward D.fst

/-- The adjunction `diskBundle D ⊣ jetBundle D`, the composite
`(ExponentiableMorphism.pullbackPushforwardAdj D.fst).comp
(ChosenPullbacksAlong.mapPullbackAdj D.snd)`. -/
def diskJetAdjunction (D : BinaryFan X X) [ChosenPullbacksAlong D.fst]
    [ExponentiableMorphism D.fst] [ChosenPullbacksAlong D.snd] :
    diskBundle D ⊣ jetBundle D :=
  (ExponentiableMorphism.pullbackPushforwardAdj D.fst).comp
    (ChosenPullbacksAlong.mapPullbackAdj D.snd)

variable {D E F : BinaryFan X X}
variable [ChosenPullbacksAlong D.fst] [ExponentiableMorphism D.fst] [ChosenPullbacksAlong D.snd]
variable [ChosenPullbacksAlong E.fst] [ExponentiableMorphism E.fst] [ChosenPullbacksAlong E.snd]

/-- For a morphism of fans `f : D ⟶ E`, the natural transformation `jetBundle E ⟶ jetBundle D`
`conjugateEquiv (diskJetAdjunction E) (diskJetAdjunction D) (diskMap f)`. -/
def jetMap (f : D ⟶ E) : jetBundle E ⟶ jetBundle D :=
  conjugateEquiv (diskJetAdjunction E) (diskJetAdjunction D) (diskMap f)

/-- Uncurrying after `jetMap f` is precomposition with `diskMap f`: for
`j : S ⟶ (jetBundle E).obj G`,
`((diskJetAdjunction D).homEquiv S G).symm (j ≫ (jetMap f).app G) =
(diskMap f).app S ≫ ((diskJetAdjunction E).homEquiv S G).symm j`. -/
theorem jetMap_uncurry (f : D ⟶ E) {S G : Over X} (j : S ⟶ (jetBundle E).obj G) :
    ((diskJetAdjunction D).homEquiv S G).symm (j ≫ (jetMap f).app G) =
      (diskMap f).app S ≫ ((diskJetAdjunction E).homEquiv S G).symm j := by
  rw [Equiv.symm_apply_eq, jetMap, Adjunction.homEquiv_conjugate, Equiv.apply_symm_apply]

omit [ChosenPullbacksAlong E.fst] [ExponentiableMorphism E.fst] [ChosenPullbacksAlong E.snd] in
/-- The identity morphism of `D` induces the identity of `jetBundle D`:
`jetMap (𝟙 D) = 𝟙 (jetBundle D)`. -/
@[simp]
theorem jetMap_id : jetMap (𝟙 D) = 𝟙 (jetBundle D) := by
  rw [jetMap, diskMap_id, conjugateEquiv_id]

/-- For `f : D ⟶ E` and `g : E ⟶ F`, `jetMap (f ≫ g) = jetMap g ≫ jetMap f`. -/
theorem jetMap_comp [ChosenPullbacksAlong F.fst] [ExponentiableMorphism F.fst]
    [ChosenPullbacksAlong F.snd] (f : D ⟶ E) (g : E ⟶ F) :
    jetMap (f ≫ g) = jetMap g ≫ jetMap f := by
  rw [jetMap, jetMap, jetMap, conjugateEquiv_comp, diskMap_comp]

/-- For an isomorphism of fans `e : D ≅ E`, the isomorphism `jetBundle E ≅ jetBundle D`
`conjugateIsoEquiv (diskJetAdjunction E) (diskJetAdjunction D) (diskIso e)`, with forward map
`jetMap e.hom` and inverse `jetMap e.inv`. -/
def jetIso (e : D ≅ E) : jetBundle E ≅ jetBundle D :=
  conjugateIsoEquiv (diskJetAdjunction E) (diskJetAdjunction D) (diskIso e)

/-- The forward map of `jetIso e` is `jetMap e.hom`. -/
@[simp]
theorem jetIso_hom (e : D ≅ E) : (jetIso e).hom = jetMap e.hom :=
  rfl

/-- The inverse of `jetIso e` is `jetMap e.inv`. -/
@[simp]
theorem jetIso_inv (e : D ≅ E) : (jetIso e).inv = jetMap e.inv :=
  rfl

/-! ## Transposes of sections -/

/-- For a section `σ : Over.mk (𝟙 X) ⟶ G` and `S : Over X`, the morphism
`S ⟶ (jetBundle D).obj G` transposing
`Over.homMk ((diskBundle D).obj S).hom ≫ σ : (diskBundle D).obj S ⟶ G` along
`diskJetAdjunction D`. -/
def sectionTranspose (D : BinaryFan X X) [ChosenPullbacksAlong D.fst]
    [ExponentiableMorphism D.fst] [ChosenPullbacksAlong D.snd] {G : Over X}
    (σ : Over.mk (𝟙 X) ⟶ G) (S : Over X) : S ⟶ (jetBundle D).obj G :=
  (diskJetAdjunction D).homEquiv S G
    (Over.homMk ((diskBundle D).obj S).hom (Category.comp_id _) ≫ σ)

omit [ChosenPullbacksAlong E.fst] [ExponentiableMorphism E.fst] [ChosenPullbacksAlong E.snd] in
/-- Uncurrying `sectionTranspose D σ S` gives `Over.homMk ((diskBundle D).obj S).hom ≫ σ`. -/
@[simp]
theorem homEquiv_symm_sectionTranspose {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (S : Over X) :
    ((diskJetAdjunction D).homEquiv S G).symm (sectionTranspose D σ S) =
      Over.homMk ((diskBundle D).obj S).hom (Category.comp_id _) ≫ σ :=
  Equiv.symm_apply_apply _ _

omit [ChosenPullbacksAlong E.fst] [ExponentiableMorphism E.fst] [ChosenPullbacksAlong E.snd] in
/-- The section transpose is natural in the parameter: for `a : T ⟶ S`,
`a ≫ sectionTranspose D σ S = sectionTranspose D σ T`. -/
@[reassoc (attr := simp)]
theorem sectionTranspose_naturality {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G) {S T : Over X}
    (a : T ⟶ S) : a ≫ sectionTranspose D σ S = sectionTranspose D σ T := by
  rw [sectionTranspose, sectionTranspose, ← Adjunction.homEquiv_naturality_left,
    ← Category.assoc]
  congr 2
  exact Over.OverMorphism.ext (Over.w ((diskBundle D).map a))

omit [ChosenPullbacksAlong E.fst] [ExponentiableMorphism E.fst] [ChosenPullbacksAlong E.snd] in
/-- The section transpose is natural in the target: for `g : G ⟶ G'`,
`sectionTranspose D (σ ≫ g) S = sectionTranspose D σ S ≫ (jetBundle D).map g`. -/
theorem sectionTranspose_comp {G G' : Over X} (σ : Over.mk (𝟙 X) ⟶ G) (g : G ⟶ G')
    (S : Over X) :
    sectionTranspose D (σ ≫ g) S = sectionTranspose D σ S ≫ (jetBundle D).map g := by
  rw [sectionTranspose, sectionTranspose, ← Adjunction.homEquiv_naturality_right,
    Category.assoc]

/-- For a morphism of fans `f : D ⟶ E`, `jetMap f` carries the section transpose for `E` to the
one for `D`: `sectionTranspose E σ S ≫ (jetMap f).app G = sectionTranspose D σ S`. -/
@[reassoc (attr := simp)]
theorem sectionTranspose_jetMap (f : D ⟶ E) {G : Over X} (σ : Over.mk (𝟙 X) ⟶ G)
    (S : Over X) : sectionTranspose E σ S ≫ (jetMap f).app G = sectionTranspose D σ S := by
  apply ((diskJetAdjunction D).homEquiv S G).symm.injective
  rw [jetMap_uncurry, homEquiv_symm_sectionTranspose, homEquiv_symm_sectionTranspose,
    ← Category.assoc]
  congr 1
  exact Over.OverMorphism.ext (Over.w ((diskMap f).app S))

end Jet

end CategoryTheory.DiskJetFan
