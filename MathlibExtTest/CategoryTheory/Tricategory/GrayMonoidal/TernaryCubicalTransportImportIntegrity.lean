/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical
import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Cub3
import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.TernaryObjectTransport
import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Tensor.Reversal

/-!
# Three-variable cubical functors: axes, postcomposition, transport, reversal

The importing examples exercise the three-variable cubical API of this cut from
outside its defining modules: the bundled `Cub₃` record over bundled strict
bicategories, its heterogeneous and same-tower postcomposition laws, the
ordinary functor `cub₃Functor` they assemble, the reindexing of a whole ternary
source along an equality of its object family, and the axis reversal that
inverts all three crossing isomorphisms.

The three source variables share one Gray universe tower; the target, and each
successive target of postcomposition, may inhabit independent towers, and the
examples below are stated so that this independence is used rather than
assumed away.

Nonclaims: nothing here asserts that a Gray tensor exists, that `cub₃Functor`
is corepresentable, or that the three-variable universal property holds. Those
belong to modules that are not part of this cut.
-/

namespace CategoryTheory.GrayMonoidal.Tests

open CategoryTheory.Gray

universe x w v xD wD vD xE wE vE

/-! ## The bundled three-variable record -/

section Record

variable {A B C : GrayMonoidal.Gray.{x, w, v}} {D : GrayMonoidal.Gray.{xD, wD, vD}}

example (F : Cub₃ A B C D) (a : A) (b : B) (c : C) : D := F.obj a b c

example (F : Cub₃ A B C D) :
    CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) F.obj := F.cubical

/-- The record is inhabited over any three bundled sources: the first projection
of `Gray.CubicalFunctor₃.proj` is cubical in each pair of variables and
satisfies the `abc → cba` hexagon. -/
example (A B C : GrayMonoidal.Gray.{x, w, v}) : Cub₃ A B C A :=
  { obj := fun a _ _ => a
    cubical := CategoryTheory.Gray.CubicalFunctor₃.proj }

example (F F' : Cub₃ A B C D) (hobj : F.obj = F'.obj) (h : HEq F.cubical F'.cubical) : F = F' :=
  Cub₃.ext hobj h

example {obj : A → B → C → D}
    {P Q : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj}
    (h : P.toCubicalData₃ = Q.toCubicalData₃) : P = Q :=
  Cub₃.cubicalFunctor₃_ext h

example {obj : A → B → C → D}
    {P Q : CubicalData₃ A.α B.α C.α D.α obj} (h₁ : P.m₁ = Q.m₁) (h₂ : P.m₂ = Q.m₂)
    (h₃ : P.m₃ = Q.m₃) (e₁₂ : HEq P.γ₁₂ Q.γ₁₂) (e₁₃ : HEq P.γ₁₃ Q.γ₁₃)
    (e₂₃ : HEq P.γ₂₃ Q.γ₂₃) : P = Q :=
  Cub₃.cubicalData₃_ext h₁ h₂ h₃ e₁₂ e₁₃ e₂₃

end Record

/-! ## Postcomposition across independent target towers -/

section Postcomp

variable {A B C : GrayMonoidal.Gray.{x, w, v}} {D : GrayMonoidal.Gray.{xD, wD, vD}}
  {E : GrayMonoidal.Gray.{xE, wE, vE}}

example (F : Cub₃ A B C D) (G : GrayMonoidal.Gray.Hom D E) (a : A) (b : B) (c : C) :
    (F.postcomp G).obj a b c = G.obj (F.obj a b c) :=
  F.postcomp_obj G a b c

example (F : Cub₃ A B C D) (G : GrayMonoidal.Gray.Hom D E) (a : A) (b : B) (c : C) :
    (F.postcomp G).obj a b c = G.obj (F.obj a b c) := rfl

end Postcomp

section PostcompTower

variable {A B C D E K : GrayMonoidal.Gray.{x, w, v}}

example (F : Cub₃ A B C D) : F.postcomp (𝟙 D) = F := F.postcomp_id

example (F : Cub₃ A B C D) (G : D ⟶ E) (H : E ⟶ K) :
    F.postcomp (G ≫ H) = (F.postcomp G).postcomp H :=
  F.postcomp_comp G H

example (F : Cub₃ A B C D) (G : GrayMonoidal.Gray.Hom D E) (H : GrayMonoidal.Gray.Hom E K) :
    F.postcomp (GrayMonoidal.Gray.Hom.comp G H) = (F.postcomp G).postcomp H :=
  F.postcomp_compH G H

end PostcompTower

/-- Heterogeneous functoriality really does cross three independent towers: the
same statement with `D`, `E` and `K` in unrelated Gray universes. -/
example {A B C : GrayMonoidal.Gray.{x, w, v}} {D : GrayMonoidal.Gray.{x, w, v}}
    {E : GrayMonoidal.Gray.{xD, wD, vD}} {K : GrayMonoidal.Gray.{xE, wE, vE}}
    (F : Cub₃ A B C D) (G : GrayMonoidal.Gray.Hom D E) (H : GrayMonoidal.Gray.Hom E K) :
    F.postcomp (GrayMonoidal.Gray.Hom.comp G H) = (F.postcomp G).postcomp H :=
  F.postcomp_compH G H

/-! ## The ordinary functor assembled from postcomposition -/

section Functor

variable {A B C D E K : GrayMonoidal.Gray.{x, w, v}}

example : GrayMonoidal.Gray.{x, w, v} ⥤ Type max v w x := cub₃Functor A B C

example (F : Cub₃ A B C D) : (cub₃Functor A B C).obj D := F

example (H : D ⟶ E) (P : Cub₃ A B C D) : (cub₃Functor A B C).map H P = P.postcomp H :=
  cub₃Functor_map_apply H P

example : (cub₃Functor A B C).map (𝟙 D) = 𝟙 ((cub₃Functor A B C).obj D) :=
  (cub₃Functor A B C).map_id D

example (G : D ⟶ E) (H : E ⟶ K) :
    (cub₃Functor A B C).map (G ≫ H) =
      (cub₃Functor A B C).map G ≫ (cub₃Functor A B C).map H :=
  (cub₃Functor A B C).map_comp G H

end Functor

/-! ## Reindexing a whole ternary source along its object family -/

section Transport

variable {A B C : GrayMonoidal.Gray.{x, w, v}} {D : GrayMonoidal.Gray.{xD, wD, vD}}
variable {obj obj' : A → B → C → D} (h : obj = obj')
  (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj')

example : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj :=
  transportTernary h F

example : HEq (transportTernary h F) F := transportTernary_heq h F

example (b : B) (c : C) : HEq ((transportTernary h F).m₁ b c) (F.m₁ b c) :=
  transportTernary_axis₁ h F b c

example (a : A) (c : C) : HEq ((transportTernary h F).m₂ a c) (F.m₂ a c) :=
  transportTernary_axis₂ h F a c

example (a : A) (b : B) : HEq ((transportTernary h F).m₃ a b) (F.m₃ a b) :=
  transportTernary_axis₃ h F a b

example (c : C) {a a' : A} (f : a ⟶ a') {b b' : B} (g : b ⟶ b') :
    HEq ((transportTernary h F).γ₁₂ c f g) (F.γ₁₂ c f g) :=
  transportTernary_gamma₁₂ h F c f g

example (b : B) {a a' : A} (f : a ⟶ a') {c c' : C} (k : c ⟶ c') :
    HEq ((transportTernary h F).γ₁₃ b f k) (F.γ₁₃ b f k) :=
  transportTernary_gamma₁₃ h F b f k

example (a : A) {b b' : B} (g : b ⟶ b') {c c' : C} (k : c ⟶ c') :
    HEq ((transportTernary h F).γ₂₃ a g k) (F.γ₂₃ a g k) :=
  transportTernary_gamma₂₃ h F a g k

example (b : B) (c : C) {a a' : A} (f : a ⟶ a') :
    ((transportTernary h F).m₁ b c).map f =
      eqToHom (congrFun (congrFun (congrFun h a) b) c) ≫ (F.m₁ b c).map f ≫
        eqToHom (congrFun (congrFun (congrFun h a') b) c).symm :=
  transportTernary_map₁ h F b c f

example (a : A) (c : C) {b b' : B} (g : b ⟶ b') :
    ((transportTernary h F).m₂ a c).map g =
      eqToHom (congrFun (congrFun (congrFun h a) b) c) ≫ (F.m₂ a c).map g ≫
        eqToHom (congrFun (congrFun (congrFun h a) b') c).symm :=
  transportTernary_map₂ h F a c g

example (a : A) (b : B) {c c' : C} (k : c ⟶ c') :
    ((transportTernary h F).m₃ a b).map k =
      eqToHom (congrFun (congrFun (congrFun h a) b) c) ≫ (F.m₃ a b).map k ≫
        eqToHom (congrFun (congrFun (congrFun h a) b) c').symm :=
  transportTernary_map₃ h F a b k

end Transport

/-- Reindexing along the identity equality returns the original record. -/
example {A B C : GrayMonoidal.Gray.{x, w, v}} {D : GrayMonoidal.Gray.{xD, wD, vD}}
    {obj : A → B → C → D}
    (F : CubicalFunctor₃ (A₁ := A.α) (A₂ := B.α) (A₃ := C.α) (D := D.α) obj) :
    transportTernary rfl F = F :=
  eq_of_heq (transportTernary_heq rfl F)

/-! ## Axis reversal -/

section Reverse

variable {A B C : GrayMonoidal.Gray.{x, w, v}} {D : GrayMonoidal.Gray.{xD, wD, vD}}
  {E : GrayMonoidal.Gray.{xE, wE, vE}}

example (F : Cub₃ A B C D) : Cub₃ C B A D := F.reverse

example (F : Cub₃ A B C D) (c : C) (b : B) (a : A) : F.reverse.obj c b a = F.obj a b c :=
  F.reverse_obj c b a

example (F : Cub₃ A B C D) : F.reverse.reverse = F := F.reverse_reverse

example (F : Cub₃ A B C D) (G : GrayMonoidal.Gray.Hom D E) :
    (F.postcomp G).reverse = F.reverse.postcomp G :=
  F.reverse_postcomp G

example (F : Cub₃ A B C D) : Cub₃.reverseEquiv F = F.reverse := rfl

example (F : Cub₃ A B C D) :
    (Cub₃.reverseEquiv (A := A) (B := B) (C := C) (D := D)).symm F.reverse = F :=
  F.reverse_reverse

end Reverse

/-! ## Axiom readbacks -/

#print axioms CategoryTheory.GrayMonoidal.Cub₃.postcomp_id
#print axioms CategoryTheory.GrayMonoidal.Cub₃.postcomp_compH
#print axioms CategoryTheory.GrayMonoidal.cub₃Functor
#print axioms CategoryTheory.GrayMonoidal.cub₃Functor_map_apply
#print axioms CategoryTheory.GrayMonoidal.transportTernary_heq
#print axioms CategoryTheory.GrayMonoidal.transportTernary_map₁
#print axioms CategoryTheory.GrayMonoidal.Cub₃.reverse_reverse
#print axioms CategoryTheory.GrayMonoidal.Cub₃.reverse_postcomp
#print axioms CategoryTheory.GrayMonoidal.Cub₃.reverseEquiv

end CategoryTheory.GrayMonoidal.Tests
