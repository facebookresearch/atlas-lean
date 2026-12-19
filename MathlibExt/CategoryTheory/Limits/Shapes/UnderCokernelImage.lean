/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.UnderCokernel
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompShortExact
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Images of fixed-source cokernel comparisons

For composable maps `a : B ⟶ U` and `u : U ⟶ V`, the fixed-source
cokernel functor gives `cokernel a ⟶ cokernel (a ≫ u)`. When `u` is
monic, its cokernel is the obstruction to this comparison being invertible.
After a monic map from `cokernel (a ≫ u)`, the same object measures whether
the image of the comparison is the whole image of that map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S : ShortComplex C} (hS : S.ShortExact) {W : C} (r : S.X₂ ⟶ W) [Mono r]

include hS

/-- In a short exact sequence, composing the first map with a monomorphism
has the full image of that monomorphism exactly when the third object is zero. -/
theorem image_comp_eq_iff_isZero :
    imageSubobject (S.f ≫ r) = imageSubobject r ↔ IsZero S.X₃ := by
  letI : Mono S.f := hS.mono_f
  have hf : imageSubobject (S.f ≫ r) = (Subobject.map r).obj (Subobject.mk S.f) := by
    rw [Subobject.map_mk]
    exact imageSubobject_mono (S.f ≫ r)
  have hr : imageSubobject r = (Subobject.map r).obj ⊤ := by
    rw [Subobject.map_top]
    exact imageSubobject_mono r
  rw [hf, hr, (Subobject.map_obj_injective r).eq_iff,
    ← Subobject.isIso_iff_mk_eq_top S.f]
  exact hS.isIso_f_iff

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {B U V W : C} (a : B ⟶ U) (u : U ⟶ V) [Mono u]

/-- The fixed-source cokernel map is invertible exactly when the cokernel
of the underlying monomorphism is zero. No invertibility is assumed. -/
theorem underCokernel_isIso_iff_isZero :
    IsIso ((underCokernel B).map
      (show Under.mk a ⟶ Under.mk (a ≫ u) from Under.homMk u rfl)) ↔
        IsZero (cokernel u) := by
  change IsIso (cokernelCompShortComplex a u).f ↔ IsZero (cokernel u)
  exact (cokernelCompShortComplex_shortExact a u).isIso_f_iff

/-- The image of a fixed-source cokernel comparison followed by a monic
map is the whole image of that map exactly when its cokernel obstruction is zero. -/
theorem underCokernel_image_eq_iff_isZero (r : cokernel (a ≫ u) ⟶ W) [Mono r] :
    imageSubobject ((underCokernel B).map
      (show Under.mk a ⟶ Under.mk (a ≫ u) from Under.homMk u rfl) ≫ r) =
        imageSubobject r ↔ IsZero (cokernel u) := by
  change imageSubobject ((cokernelCompShortComplex a u).f ≫ r) = imageSubobject r ↔ _
  exact (cokernelCompShortComplex_shortExact a u).image_comp_eq_iff_isZero r

end CategoryTheory.Limits
