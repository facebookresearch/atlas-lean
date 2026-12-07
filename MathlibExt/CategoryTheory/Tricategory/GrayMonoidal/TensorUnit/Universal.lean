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

public import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.TensorUnit.TerminalFunctor
public import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Representable

/-!
# The complete terminal-unit cubical universal properties

Cubical functors from the terminal two-category and a strict two-category
are exactly strict functors from the latter. Both inverse laws retain the
whole original values. Target universes are independent of the source
triple. These constructions identify the actual terminal tensor unit.

## References

* Nick Gurski, *An algebraic theory of tricategories*, manuscript of 9 March
  2007, §§5.1–5.3, printed pp.59–68.
-/

@[expose] public section

namespace CategoryTheory.GrayMonoidal.TensorUnit

open Bicategory CategoryTheory.Gray CategoryTheory.Functor Opposite

universe x w v xC wC vC

variable {A : Gray.{x, w, v}} {C : Gray.{xC, wC, vC}}

/-- The original unique object of the terminal two-category. -/
def point : Gray.Terminal.{v} := ⟨⟩

/-- A strict map determines a complete cubical functor with the terminal
source in its first variable. -/
noncomputable def cubicalLeft (G : Gray.Hom A C) : Cub Gray.unit.{x, w, v} A C where
  obj _ a := G.obj a
  cubical :=
    { left := fun b => StrictFunctor.const (G.obj b)
      right := fun _ => G.functor
      γ := fun {_ _} _ {b b'} g =>
        (eqToIso ((Category.comp_id (G.functor.map g)).trans
            (Category.id_comp (G.functor.map g)).symm) :
          G.functor.map g ≫ 𝟙 (G.obj b') ≅ 𝟙 (G.obj b) ≫ G.functor.map g)
      isCubical := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
          with_unfolding_all
            dsimp (config := { instances := true }) only [StrictFunctor.const, eqToIso]
        all_goals
          with_unfolding_all
            simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
              eqToIso.hom, eqToIso.inv,
              Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight,
              Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
            repeat erw [eqToHom_trans] }

/-- A strict map determines a complete cubical functor with the terminal
source in its second variable. -/
noncomputable def cubicalRight (G : Gray.Hom A C) : Cub A Gray.unit.{x, w, v} C where
  obj a _ := G.obj a
  cubical :=
    { left := fun _ => G.functor
      right := fun a => StrictFunctor.const (G.obj a)
      γ := fun {a a'} f {_ _} _ =>
        (eqToIso ((Category.id_comp (G.functor.map f)).trans
            (Category.comp_id (G.functor.map f)).symm) :
          𝟙 (G.obj a) ≫ G.functor.map f ≅ G.functor.map f ≫ 𝟙 (G.obj a'))
      isCubical := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
          with_unfolding_all
            dsimp (config := { instances := true }) only [StrictFunctor.const, eqToIso]
        all_goals
          with_unfolding_all
            simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
              eqToIso.hom, eqToIso.inv,
              Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight,
              Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
            repeat erw [eqToHom_trans] }

private theorem leftFunctor_ext {obj : Gray.Terminal.{v} → A → C}
    (F G : CubicalFunctor (A := (Gray.unit.{x, w, v}).α) (B := A.α) (C := C.α) obj)
    (hR : F.right point = G.right point) : F = G := by
  obtain ⟨⟨LF, RF, γF⟩, hF⟩ := F
  obtain ⟨⟨LG, RG, γG⟩, hG⟩ := G
  have hR' : RF = RG := by
    funext u
    cases u
    exact hR
  subst hR'
  have hL : LF = LG := by
    funext a
    exact StrictFunctor.terminal_ext (LF a) (LG a)
  subst hL
  have hγ : @γF = @γG := by
    funext u u' f a a' g
    cases u
    cases u'
    cases f
    apply Iso.ext
    exact (hF.γ_id_left (a := point) g).trans (hG.γ_id_left (a := point) g).symm
  subst hγ
  rfl

private theorem rightFunctor_ext {obj : A → Gray.Terminal.{v} → C}
    (F G : CubicalFunctor (A := A.α) (B := (Gray.unit.{x, w, v}).α) (C := C.α) obj)
    (hL : F.left point = G.left point) : F = G := by
  obtain ⟨⟨LF, RF, γF⟩, hF⟩ := F
  obtain ⟨⟨LG, RG, γG⟩, hG⟩ := G
  have hL' : LF = LG := by
    funext u
    cases u
    exact hL
  subst hL'
  have hR : RF = RG := by
    funext a
    exact StrictFunctor.terminal_ext (RF a) (RG a)
  subst hR
  have hγ : @γF = @γG := by
    funext a a' f u u' g
    cases u
    cases u'
    cases g
    apply Iso.ext
    exact (hF.γ_id_right f point).trans (hG.γ_id_right f point).symm
  subst hγ
  rfl

/-- A cubical value with the terminal first variable is determined by its
common object map and complete restriction to the other variable. -/
theorem left_ext (F G : Cub Gray.unit.{x, w, v} A C)
    (hobj : F.obj = G.obj) (hR : HEq (F.cubical.right point) (G.cubical.right point)) : F = G := by
  cases F with
  | mk objF dataF =>
    cases G with
    | mk objG dataG =>
      dsimp only at hobj hR
      cases hobj
      exact congrArg (Cub.mk objF) (leftFunctor_ext dataF dataG (eq_of_heq hR))

/-- A cubical value with the terminal second variable is determined by its
common object map and complete restriction to the other variable. -/
theorem right_ext (F G : Cub A Gray.unit.{x, w, v} C)
    (hobj : F.obj = G.obj) (hL : HEq (F.cubical.left point) (G.cubical.left point)) : F = G := by
  cases F with
  | mk objF dataF =>
    cases G with
    | mk objG dataG =>
      dsimp only at hobj hL
      cases hobj
      exact congrArg (Cub.mk objF) (rightFunctor_ext dataF dataG (eq_of_heq hL))

/-- The entire cubical functor on the left unit corresponds to the entire
strict map, with an independent target universe triple. -/
noncomputable def leftEquiv (A : Gray.{x, w, v}) (C : Gray.{xC, wC, vC}) :
    Cub Gray.unit A C ≃ Gray.Hom A C where
  toFun F := ⟨fun a => F.obj point a, F.cubical.right point⟩
  invFun := cubicalLeft
  left_inv F := by
    apply left_ext
    · funext u a
      cases u
      with_unfolding_all rfl
    · with_unfolding_all rfl
  right_inv _ := by with_unfolding_all rfl

/-- The entire cubical functor on the right unit corresponds to the entire
strict map, with an independent target universe triple. -/
noncomputable def rightEquiv (A : Gray.{x, w, v}) (C : Gray.{xC, wC, vC}) :
    Cub A Gray.unit C ≃ Gray.Hom A C where
  toFun F := ⟨fun a => F.obj a point, F.cubical.left point⟩
  invFun := cubicalRight
  left_inv F := by
    apply right_ext
    · funext a u
      cases u
      with_unfolding_all rfl
    · with_unfolding_all rfl
  right_inv _ := by with_unfolding_all rfl

/-- Reconstructing from the left unit restriction recovers every original cell. -/
theorem leftEquiv_reconstruct (F : Cub Gray.unit.{x, w, v} A C) :
    (leftEquiv A C).symm (leftEquiv A C F) = F :=
  (leftEquiv A C).symm_apply_apply F

/-- Reconstructing from the right unit restriction recovers every original cell. -/
theorem rightEquiv_reconstruct (F : Cub A Gray.unit.{x, w, v} C) :
    (rightEquiv A C).symm (rightEquiv A C F) = F :=
  (rightEquiv A C).symm_apply_apply F

/-- The left-unit equivalence is natural in the ordinary category of strict two-categories. -/
noncomputable def leftIso (A : Gray.{x, w, v}) :
    cubFunctor Gray.unit A ≅ coyoneda.obj (op A) :=
  NatIso.ofComponents (fun C => (leftEquiv A C).toIso) (by
    intro X Y K
    ext F
    with_unfolding_all rfl)

/-- The right-unit equivalence is natural in the ordinary category of strict two-categories. -/
noncomputable def rightIso (A : Gray.{x, w, v}) :
    cubFunctor A Gray.unit ≅ coyoneda.obj (op A) :=
  NatIso.ofComponents (fun C => (rightEquiv A C).toIso) (by
    intro X Y K
    ext F
    with_unfolding_all rfl)

/-- The original strict two-category corepresents the left-unit cubical functor. -/
noncomputable def isTensorUnitLeft (A : Gray.{x, w, v}) : IsTensorOf Gray.unit A A :=
  (Functor.CorepresentableBy.coyoneda (op A)).ofIso (leftIso A).symm

/-- The original strict two-category corepresents the right-unit cubical functor. -/
noncomputable def isTensorUnitRight (A : Gray.{x, w, v}) : IsTensorOf A Gray.unit A :=
  (Functor.CorepresentableBy.coyoneda (op A)).ofIso (rightIso A).symm

end CategoryTheory.GrayMonoidal.TensorUnit
