/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentFiber

/-!
# Equalizers of pointed tangent bundles

For a pointed closed object and an equalizer inclusion `i : E ⟶ M` of `f, g : M ⟶ N`,
restrict the two ambient bundles to `E` along `i` and `i ≫ f = i ≫ g`. The tangent bundle of
`E` is the equalizer in `Over E` of the induced maps between those restricted bundles.
Only the stated equalizer and the two restrictions need to exist.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.PointedTangent

open Category Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D : C} [Closed D] (zero : 𝟙_ C ⟶ D)
  {S M N : C}

/-- The restriction to `S` of the tangent bundle of `M` along `x : S ⟶ M`,
regarded as an object of `Over S` using the base leg of the chosen pullback. -/
abbrev restrictedBundle (x : S ⟶ M) [HasPullback ((projection zero).app M) x] : Over S :=
  Over.mk (fiberBase zero x)

/-- If `x ≫ f = y`, the tangent map of `f` yields a morphism from the bundle restricted
along `x` to the bundle restricted along `y`, over the shared parameter `S`. -/
@[simps! left]
def restrictedBundleMap {x : S ⟶ M} {y : S ⟶ N} (f : M ⟶ N) (h : x ≫ f = y)
    [HasPullback ((projection zero).app M) x] [HasPullback ((projection zero).app N) y] :
    restrictedBundle zero x ⟶ restrictedBundle zero y :=
  Over.homMk (fiberMap zero (𝟙 S) f (h.trans (Category.id_comp y).symm)) (by
    change fiberMap zero (𝟙 S) f _ ≫ fiberBase zero y = fiberBase zero x
    rw [fiberMap_base, Category.comp_id])

/-- The path leg of the map of restricted bundles is the original path followed by `f`. -/
@[reassoc (attr := simp)]
theorem restrictedBundleMap_path {x : S ⟶ M} {y : S ⟶ N} (f : M ⟶ N) (h : x ≫ f = y)
    [HasPullback ((projection zero).app M) x] [HasPullback ((projection zero).app N) y] :
    (restrictedBundleMap zero f h).left ≫ fiberPath zero y =
      fiberPath zero x ≫ (ihom D).map f :=
  fiberMap_path zero (𝟙 S) f (h.trans (Category.id_comp y).symm)

variable (f g : M ⟶ N) [HasEqualizer f g]
  [HasPullback ((projection zero).app M) (equalizer.ι f g)]

/-- The tangent map of the equalizer leg, lifted to the restricted ambient bundle over the
same equalizer base, with base projection the tangent projection of the equalizer. -/
def bundleEqualizerInclusion : bundle zero (equalizer f g) ⟶
    restrictedBundle zero (equalizer.ι f g) :=
  Over.homMk (pullback.lift ((ihom D).map (equalizer.ι f g))
    ((projection zero).app (equalizer f g)) ((projection zero).naturality (equalizer.ι f g)))
    (pullback.lift_snd _ _ _)

/-- Composing the equalizer bundle inclusion with the path leg gives the tangent map of
`equalizer.ι f g`. -/
@[reassoc (attr := simp)]
theorem bundleEqualizerInclusion_path :
    (bundleEqualizerInclusion zero f g).left ≫ fiberPath zero (equalizer.ι f g) =
      (ihom D).map (equalizer.ι f g) := pullback.lift_fst _ _ _

/-- The equalizer bundle inclusion is over the identity of the equalizer base. -/
@[reassoc (attr := simp)]
theorem bundleEqualizerInclusion_base :
    (bundleEqualizerInclusion zero f g).left ≫ fiberBase zero (equalizer.ι f g) =
      (projection zero).app (equalizer f g) := pullback.lift_snd _ _ _

variable [HasPullback ((projection zero).app N) (equalizer.ι f g ≫ f)]

/-- The map of restricted bundles over the equalizer base induced by `f`. -/
abbrev bundleEqualizerLeft : restrictedBundle zero (equalizer.ι f g) ⟶
    restrictedBundle zero (equalizer.ι f g ≫ f) := restrictedBundleMap zero f rfl

/-- The map of restricted bundles over the equalizer base induced by `g`, with the same
codomain as `bundleEqualizerLeft` by the equalizer equation. -/
abbrev bundleEqualizerRight : restrictedBundle zero (equalizer.ι f g) ⟶
    restrictedBundle zero (equalizer.ι f g ≫ f) :=
  restrictedBundleMap zero g (equalizer.condition f g).symm

/-- The tangent bundle of the chosen equalizer is a fork over its base for the two restricted
ambient tangent maps. Its leg is `bundleEqualizerInclusion`. -/
abbrev bundleEqualizerFork : Fork (bundleEqualizerLeft zero f g) (bundleEqualizerRight zero f g) :=
  Fork.ofι (bundleEqualizerInclusion zero f g) (by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ fiberPath zero (equalizer.ι f g ≫ f) = (_ ≫ _) ≫ fiberPath zero _
      simp only [Category.assoc, bundleEqualizerLeft, bundleEqualizerRight,
        restrictedBundleMap_path, bundleEqualizerInclusion_path_assoc]
      exact ((ihom D).map_comp _ _).symm.trans
        (((ihom D).congr_map (equalizer.condition f g)).trans ((ihom D).map_comp _ _))
    · exact (Over.w (bundleEqualizerInclusion zero f g ≫ bundleEqualizerLeft zero f g)).trans
        (Over.w (bundleEqualizerInclusion zero f g ≫ bundleEqualizerRight zero f g)).symm)

/-- The chosen equalizer tangent bundle fork is limiting in `Over (equalizer f g)`.
Its lift is the equalizer lift of the underlying path component through the right adjoint
`ihom D`; the base equation follows by cancellation of the equalizer inclusion. -/
def bundleEqualizerForkIsLimit : IsLimit (bundleEqualizerFork zero f g) := by
  let i := equalizer.ι f g
  let hi := isLimitOfHasEqualizerOfPreservesLimit (ihom D) f g
  refine Fork.IsLimit.mk' _ fun s ↦ ?_
  let p := s.ι.left ≫ fiberPath zero i
  have hp : p ≫ (ihom D).map f = p ≫ (ihom D).map g := by
    have hh := congrArg (fun m ↦ m.left ≫ fiberPath zero (equalizer.ι f g ≫ f)) s.condition
    simpa only [Over.comp_left, Category.assoc, bundleEqualizerLeft, bundleEqualizerRight,
      restrictedBundleMap_path, p, i] using hh
  let t : s.pt.left ⟶ (bundle zero (equalizer f g)).left := hi.lift (Fork.ofι p hp)
  have ht : t ≫ (ihom D).map i = p := Fork.IsLimit.lift_ι hi
  have hb : t ≫ (projection zero).app (equalizer f g) = s.pt.hom := by
    apply (cancel_mono i).1
    let path : s.pt.left ⟶ (ihom D).obj (equalizer f g) := t
    change (path ≫ (projection zero).app (equalizer f g)) ≫ i = s.pt.hom ≫ i
    have hn : (ihom D).map i ≫ (projection zero).app M =
        (projection zero).app (equalizer f g) ≫ i := (projection zero).naturality i
    have hpath : path ≫ (ihom D).map i = p := ht
    rw [Category.assoc, ← hn, ← Category.assoc, hpath]
    change (s.ι.left ≫ fiberPath zero i) ≫ (projection zero).app M = s.pt.hom ≫ i
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun m ↦ m ≫ i) (Over.w s.ι)
  refine ⟨Over.homMk t hb, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (t ≫ (bundleEqualizerInclusion zero f g).left) ≫ fiberPath zero i =
        s.ι.left ≫ fiberPath zero i
      rw [Category.assoc, bundleEqualizerInclusion_path, ht]
    · change (t ≫ (bundleEqualizerInclusion zero f g).left) ≫ fiberBase zero i =
        s.ι.left ≫ fiberBase zero i
      rw [Category.assoc, bundleEqualizerInclusion_base]
      exact hb.trans (Over.w s.ι).symm
  · intro l hl
    apply Over.OverMorphism.ext
    apply Fork.IsLimit.hom_ext hi
    change l.left ≫ (ihom D).map i = t ≫ (ihom D).map i
    rw [ht]
    have hh := congrArg (fun m ↦ m.left ≫ fiberPath zero i) hl
    change (l.left ≫ (bundleEqualizerInclusion zero f g).left) ≫ fiberPath zero i = p at hh
    rwa [Category.assoc, bundleEqualizerInclusion_path] at hh

/-- The tangent bundle of the chosen equalizer is canonically isomorphic to the chosen
slice equalizer of the two restricted ambient tangent maps. -/
def bundleEqualizerIso
    [HasEqualizer (bundleEqualizerLeft zero f g) (bundleEqualizerRight zero f g)] :
    bundle zero (equalizer f g) ≅
      equalizer (bundleEqualizerLeft zero f g) (bundleEqualizerRight zero f g) :=
  (bundleEqualizerForkIsLimit zero f g).conePointUniqueUpToIso (limit.isLimit _)

/-- The forward slice comparison intertwines its equalizer leg with the tangent map
into the restricted ambient bundle. -/
@[reassoc (attr := simp)]
theorem bundleEqualizerIso_hom_ι
    [HasEqualizer (bundleEqualizerLeft zero f g) (bundleEqualizerRight zero f g)] :
    (bundleEqualizerIso zero f g).hom ≫ equalizer.ι _ _ = bundleEqualizerInclusion zero f g :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- In the reverse direction the comparison sends the tangent inclusion to the chosen
slice equalizer leg. -/
@[reassoc (attr := simp)]
theorem bundleEqualizerIso_inv_ι
    [HasEqualizer (bundleEqualizerLeft zero f g) (bundleEqualizerRight zero f g)] :
    (bundleEqualizerIso zero f g).inv ≫ bundleEqualizerInclusion zero f g = equalizer.ι _ _ :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

end CategoryTheory.PointedTangent
