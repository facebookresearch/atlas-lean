/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Cub3
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical

/-!
# Complete original ternary source object transport

An actual equality of ternary object families reindexes every strict
source axis and every original crossing Iso. The entire original source
hexagon and pairwise cubical equations remain those of the given family.
This isolates the endpoint transport required by original component
associativity before specializing it to category associativity.
-/

@[expose] public section

namespace CategoryTheory.GrayMonoidal

open Bicategory CategoryTheory.Gray

universe xA wA vA xB wB vB xC wC vC xD wD vD

variable {A : Gray.{xA, wA, vA}} {B : Gray.{xB, wB, vB}}
  {C : Gray.{xC, wC, vC}} {D : Gray.{xD, wD, vD}}

/-- Reindex the whole original ternary source value by the actual equality of its object family. -/
def transportTernary {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj') :
    CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj := by
  cases h
  exact F

/-- Actual object-family transport preserves the entire original ternary source record
heterogeneously. -/
theorem transportTernary_heq {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj') :
    HEq (transportTernary h F) F := by
  cases h
  rfl

/-- The first complete source axis retains its original strict-functor data under the same
object transport. -/
theorem transportTernary_axis₁ {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj') (b : B) (c : C) :
    HEq ((transportTernary h F).m₁ b c) (F.m₁ b c) := by
  cases h
  rfl

/-- The complete second source axis survives the actual original object-family equality. -/
theorem transportTernary_axis₂ {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj') (a : A) (c : C) :
    HEq ((transportTernary h F).m₂ a c) (F.m₂ a c) := by
  cases h
  rfl

/-- The third source axis retains both native cell maps and all strict constraints under the
same transport. -/
theorem transportTernary_axis₃ {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj') (a : A) (b : B) :
    HEq ((transportTernary h F).m₃ a b) (F.m₃ a b) := by
  cases h
  rfl

/-- Both directions of the original first/second crossing remain under actual ternary object
transport. -/
theorem transportTernary_gamma₁₂ {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj') (c : C)
    {a a' : A} (f : a ⟶ a') {b b' : B} (g : b ⟶ b') :
    HEq ((transportTernary h F).γ₁₂ c f g) (F.γ₁₂ c f g) := by
  cases h
  rfl

/-- The complete first/third crossing is preserved with its original target object family. -/
theorem transportTernary_gamma₁₃ {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj') (b : B)
    {a a' : A} (f : a ⟶ a') {c c' : C} (k : c ⟶ c') :
    HEq ((transportTernary h F).γ₁₃ b f k) (F.γ₁₃ b f k) := by
  cases h
  rfl

/-- The complete second/third crossing retains the same original Iso in both directions. -/
theorem transportTernary_gamma₂₃ {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj') (a : A)
    {b b' : B} (g : b ⟶ b') {c c' : C} (k : c ⟶ c') :
    HEq ((transportTernary h F).γ₂₃ a g k) (F.γ₂₃ a g k) := by
  cases h
  rfl

/-- A complete first-axis source map is the same actual arrow after its proved object transports. -/
theorem transportTernary_map₁ {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj')
    (b : B) (c : C) {a a' : A} (f : a ⟶ a') :
    ((transportTernary h F).m₁ b c).map f =
      eqToHom (congrFun (congrFun (congrFun h a) b) c) ≫ (F.m₁ b c).map f ≫
        eqToHom (congrFun (congrFun (congrFun h a') b) c).symm := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The second-axis map retains both original source object bookends. -/
theorem transportTernary_map₂ {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj')
    (a : A) (c : C) {b b' : B} (g : b ⟶ b') :
    ((transportTernary h F).m₂ a c).map g =
      eqToHom (congrFun (congrFun (congrFun h a) b) c) ≫ (F.m₂ a c).map g ≫
        eqToHom (congrFun (congrFun (congrFun h a) b') c).symm := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The third-axis map retains the same two proved object equalities. -/
theorem transportTernary_map₃ {obj obj' : A → B → C → D} (h : obj = obj')
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj')
    (a : A) (b : B) {c c' : C} (k : c ⟶ c') :
    ((transportTernary h F).m₃ a b).map k =
      eqToHom (congrFun (congrFun (congrFun h a) b) c) ≫ (F.m₃ a b).map k ≫
        eqToHom (congrFun (congrFun (congrFun h a) b) c').symm := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end CategoryTheory.GrayMonoidal
