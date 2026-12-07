/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleImageLocal
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Local image sieves under pullback of sheaf modules

For a pullback of `f : M ⟶ N` along `g : P ⟶ N`, the arrows on which a section of `P`
lifts to the pullback are exactly those on which its image under `g` lifts along `f`.
Consequently the section belongs to the image of the pullback projection if and only if
this original image sieve is covering.
-/

public section

open CategoryTheory Limits Opposite

universe u v r w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace SheafOfModules

variable {R : Sheaf J RingCat.{r}} {M N P : SheafOfModules.{w} R}

/-- The image sieve of the native pullback projection at `s` is the original image sieve at
`g(s)`. Over each arrow the evaluated pullback pairs a source witness with the prescribed
restriction of `s`. No covering or global lift is required. -/
theorem imageSieve_pullback_snd (f : M ⟶ N) (g : P ⟶ N) (U : C) (s : P.val.obj (op U)) :
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map (pullback.snd f g).val)
      (U := U) s =
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map f.val)
      (U := U) (g.val.app (op U) s) := by
  ext V i
  let ev : SheafOfModules.{w} R ⥤ Type w := evaluation R (op V) ⋙ CategoryTheory.forget _
  have h := ev.map_isPullback (IsPullback.of_hasPullback f g)
  change P.val.map i.op s ∈ Set.range (ev.map (pullback.snd f g)) ↔
    N.val.map i.op (g.val.app (op U) s) ∈ Set.range (ev.map f)
  rw [Types.range_snd_of_isPullback h]
  exact Iff.of_eq (congrArg (fun x : N.val.obj (op V) ↦ x ∈ Set.range (ev.map f))
    (PresheafOfModules.naturality_apply g.val i.op s))

end SheafOfModules

namespace CategoryTheory.ModuleObj

variable (J) (R : Sheaf J CommRingCat.{w})
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {M N P : SheafOfModules.{w} (underlyingRingSheaf J R)}

/-- A section has a unique lift along the image inclusion of the native pullback projection
if and only if its image under the base-change map has a covering original image sieve. -/
theorem existsUnique_pullbackImageSection_iff (f : M ⟶ N) (g : P ⟶ N) (U : C)
    (s : P.val.obj (op U)) :
    (∃! t : (image (pullback.snd f g)).val.obj (op U),
      (image.ι (pullback.snd f g)).val.app (op U) t = s) ↔
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf (underlyingRingSheaf J R).obj).map f.val)
      (U := U) (g.val.app (op U) s) ∈ J U := by
  rw [← SheafOfModules.imageSieve_pullback_snd f g U s]
  constructor
  · rintro ⟨t, ht, _⟩
    let q := internalImageSections J R (pullback.snd f g) U t
    have hq : q.val = s := (internalImageSections_val J R (pullback.snd f g) U t).trans ht
    exact hq ▸ q.property
  · exact existsUnique_internalImageSection J R (pullback.snd f g) U s

end CategoryTheory.ModuleObj
