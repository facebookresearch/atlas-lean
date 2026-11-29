/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Base change of sections and of morphisms over a scheme

For a morphism of schemes `b : T ⟶ S`, this file defines the base change `T ⟶ X ×_S T` of a
section of a morphism `X ⟶ S`, and the base change `X ×_S T ⟶ Y ×_S T` of a morphism `X ⟶ Y`
over `S`, the underlying morphism of its image under Mathlib's pullback functor
`Over.pullback b`, with its identity and composition laws.

## Main definitions

* `AlgebraicGeometry.baseChangeSection`: the base change `T → X ×_S T` of a section of `X → S`.
* `AlgebraicGeometry.baseChangeMap`: the base change of a morphism over `S`, with
  `AlgebraicGeometry.baseChangeMap_id` and `AlgebraicGeometry.baseChangeMap_comp`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X S T : Scheme.{u}}

/-- **The base change of a section.** For a morphism `g : X ⟶ S`, a section `s : S ⟶ X` of `g`
(`s ≫ g = 𝟙 S`) and a morphism `b : T ⟶ S`, this is the section `T ⟶ X ×_S T` of the second
projection whose first component is `b ≫ s`. -/
noncomputable def baseChangeSection (g : X ⟶ S) (s : S ⟶ X) (hs : s ≫ g = 𝟙 S) (b : T ⟶ S) :
    T ⟶ pullback g b :=
  pullback.lift (b ≫ s) (𝟙 T) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

@[reassoc (attr := simp)]
theorem baseChangeSection_fst (g : X ⟶ S) (s : S ⟶ X) (hs : s ≫ g = 𝟙 S) (b : T ⟶ S) :
    baseChangeSection g s hs b ≫ pullback.fst g b = b ≫ s :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseChangeSection_snd (g : X ⟶ S) (s : S ⟶ X) (hs : s ≫ g = 𝟙 S) (b : T ⟶ S) :
    baseChangeSection g s hs b ≫ pullback.snd g b = 𝟙 T :=
  pullback.lift_snd _ _ _

/-- **The base change of a morphism over `S`.** For `S`-schemes `f : X ⟶ S`, `g : Y ⟶ S`, an
`S`-morphism `φ : X ⟶ Y` (`φ ≫ g = f`) and a morphism `b : T ⟶ S`, this is the induced
`T`-morphism `X ×_S T ⟶ Y ×_S T`: the underlying morphism of the image of `φ` under Mathlib's
pullback functor `Over.pullback b : Over S ⥤ Over T`. -/
noncomputable def baseChangeMap {Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (φ : X ⟶ Y)
    (h : φ ≫ g = f) (b : T ⟶ S) : pullback f b ⟶ pullback g b :=
  ((Over.pullback b).map (Over.homMk φ h : Over.mk f ⟶ Over.mk g)).left

@[reassoc (attr := simp)]
theorem baseChangeMap_fst {Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (φ : X ⟶ Y)
    (h : φ ≫ g = f) (b : T ⟶ S) :
    baseChangeMap f g φ h b ≫ pullback.fst g b = pullback.fst f b ≫ φ := by
  simp [baseChangeMap]

@[reassoc (attr := simp)]
theorem baseChangeMap_snd {Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (φ : X ⟶ Y)
    (h : φ ≫ g = f) (b : T ⟶ S) :
    baseChangeMap f g φ h b ≫ pullback.snd g b = pullback.snd f b := by
  simp [baseChangeMap]

/-- The base change of the identity is the identity (functoriality of `Over.pullback b`). -/
@[simp]
theorem baseChangeMap_id (f : X ⟶ S) (b : T ⟶ S) :
    baseChangeMap f f (𝟙 X) (Category.id_comp f) b = 𝟙 _ := by
  simp only [baseChangeMap]
  rw [show (Over.homMk (𝟙 X) (Category.id_comp f) : Over.mk f ⟶ Over.mk f) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id]
  rfl

/-- The base change of a composite is the composite (functoriality of `Over.pullback b`). -/
theorem baseChangeMap_comp {Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (k : Z ⟶ S) (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) (hφ : φ ≫ g = f) (hψ : ψ ≫ k = g) (b : T ⟶ S) :
    baseChangeMap f k (φ ≫ ψ) (by rw [Category.assoc, hψ, hφ]) b =
      baseChangeMap f g φ hφ b ≫ baseChangeMap g k ψ hψ b := by
  simp only [baseChangeMap]
  rw [← Over.comp_left, ← CategoryTheory.Functor.map_comp]
  rfl

end AlgebraicGeometry
