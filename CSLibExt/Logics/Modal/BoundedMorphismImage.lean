/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Set.Basic

/-!
# The image of a Kripke bounded morphism

The back condition makes the range successor-closed. Restricting the target to that range
factors any bounded morphism into a surjective bounded morphism and an injective bounded
inclusion. Thus the source and image agree on global modal validity, even if the source map
misses worlds in the full target.
-/

@[expose] public section

namespace Cslib.Modal.BoundedMorphism

variable {Atom W V : Type*} {M : KripkeModel W Atom} {N : KripkeModel V Atom}

/-- Every successor of an image world is again in the image. -/
theorem range_succ_closed (f : BoundedMorphism M N) {v w : V}
    (hv : v ∈ Set.range f) (h : N.rel v w) : w ∈ Set.range f := by
  obtain ⟨x, rfl⟩ := hv
  obtain ⟨y, _, hy⟩ := f.back h
  exact ⟨y, hy⟩

/-- In the image, each target edge is the image of a source edge, even with its source endpoint
fixed to a chosen representative. -/
theorem rel_image_iff (f : BoundedMorphism M N) (x : W) (v : V) :
    N.rel (f x) v ↔ ∃ y, M.rel x y ∧ f y = v :=
  ⟨f.back, fun ⟨_, h, hy⟩ => hy ▸ f.forth h⟩

/-- The target model restricted to the range of the morphism. -/
def imageModel (f : BoundedMorphism M N) : KripkeModel (Set.range f) Atom where
  nonempty_world := by
    obtain ⟨x⟩ := M.nonempty_world
    exact ⟨⟨f x, ⟨x, rfl⟩⟩⟩
  rel v w := N.rel v.val w.val
  valuation v a := N.valuation v.val a

/-- Corestrict a bounded morphism to its image. -/
def toImage (f : BoundedMorphism M N) : BoundedMorphism M f.imageModel where
  toFun x := ⟨f x, ⟨x, rfl⟩⟩
  atom_iff := f.atom_iff
  forth h := f.forth h
  back := by
    intro x v h
    obtain ⟨y, hy, eq⟩ := f.back h
    exact ⟨y, hy, Subtype.ext eq⟩

/-- Inclusion of the image into the target is bounded by successor closure of the range. -/
def imageInclusion (f : BoundedMorphism M N) : BoundedMorphism f.imageModel N where
  toFun v := v.val
  atom_iff _ _ := Iff.rfl
  forth h := h
  back := by
    intro v w h
    exact ⟨⟨w, f.range_succ_closed v.property h⟩, h, rfl⟩

/-- The corestriction is onto the image. -/
theorem toImage_surjective (f : BoundedMorphism M N) : Function.Surjective f.toImage := by
  intro v
  obtain ⟨x, hx⟩ := v.property
  exact ⟨x, Subtype.ext hx⟩

/-- The image inclusion is one-to-one. -/
theorem imageInclusion_injective (f : BoundedMorphism M N) : Function.Injective f.imageInclusion :=
  fun _ _ h => Subtype.ext h

/-- The bounded corestriction followed by the bounded inclusion is the original morphism. -/
theorem imageInclusion_comp_toImage (f : BoundedMorphism M N) :
    f.imageInclusion.comp f.toImage = f :=
  BoundedMorphism.ext _ _ fun _ => rfl

/-- The source and its image agree on global validity for their specified valuations. -/
theorem valid_iff_image (f : BoundedMorphism M N) (φ : Formula Atom) :
    M.Valid φ ↔ f.imageModel.Valid φ :=
  f.toImage.valid_iff_of_surjective f.toImage_surjective φ

end Cslib.Modal.BoundedMorphism
