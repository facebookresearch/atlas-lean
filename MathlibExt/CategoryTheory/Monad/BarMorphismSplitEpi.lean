/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Data.ZMod.Basic

/-! A section of the carrier map gives sections of the evaluated bar maps, whose terms
are free algebras. It need not give a section of the original algebra map: reduction
from the integers modulo two has a section on carriers but no additive section. -/

@[expose] public noncomputable section

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C} {A B : T.Algebra}

/-- The simplicial component of `emHom` evaluated at the discrete point in degree `n`. -/
abbrev emHomDegree (φ : A ⟶ B) (n : ℕ) :=
  emEvalAlgebra.map ((emHom φ).left.app (Opposite.op (SimplexCategory.mk n)))

/-- A carrier section induces a section of the evaluated bar component by the free-algebra
functor applied to its image under the degree's monad power. -/
def emHomDegreeSplitEpi (φ : A ⟶ B) (s : B.A ⟶ A.A) (hs : s ≫ φ.f = 𝟙 _) (n : ℕ) :
    SplitEpi (emHomDegree φ n) where
  section_ := T.free.map ((monadPow T n).map s)
  id := by
    have he : emHomDegree φ n = T.free.map ((monadPow T n).map φ.f) := by
      change ((emHom φ).left.app (Opposite.op (SimplexCategory.mk n))).app
        (Discrete.mk PUnit.unit) = _
      rw [emHom_left, twoSidedBarHom_app_app_op_mk]
      change T.free.map ((monadPow T n).map φ.f) ≫ 𝟙 _ = _
      rw [Category.comp_id]
    rw [he]
    change T.free.map ((monadPow T n).map s) ≫ T.free.map ((monadPow T n).map φ.f) =
      𝟙 (T.free.obj ((monadPow T n).obj B.A))
    rw [← Functor.map_comp, ← Functor.map_comp, hs, Functor.map_id, Functor.map_id]

namespace AdditiveBar

/-- The monad of the free abelian group adjunction on types. -/
abbrev freeAbelianMonad : Monad Type := AddCommGrpCat.adj.toMonad

/-- The algebra morphism of reduction modulo two under the free abelian group comparison. -/
def modTwoHom : (comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of ℤ) ⟶
    (comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of (ZMod 2)) :=
  (comparison AddCommGrpCat.adj).map (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2)))

/-- The least nonnegative representative is a section of reduction on the carriers. -/
def residueSection : (ZMod 2 : Type) ⟶ (ℤ : Type) := ↾fun x ↦ (x.val : ℤ)

/-- The section on carriers reduces to the original residue. -/
theorem residueSection_comp : residueSection ≫ modTwoHom.f = 𝟙 _ := by
  ext x
  change (((x.val : ℕ) : ℤ) : ZMod 2) = x
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem comparison_action {G : Type} [AddCommGroup G] (z : FreeAbelianGroup G) :
    ((comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of G)).a z =
      FreeAbelianGroup.lift (fun x : G ↦ x) z := by
  change AddCommGrpCat.adj.counit.app (AddCommGrpCat.of G) z = _
  rw [← AddCommGrpCat.adj.homEquiv_symm_id]
  unfold AddCommGrpCat.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private theorem comparison_hom_add {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : (comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of G) ⟶
      (comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of H)) (x y : G) :
    let carrier : G → H := fun a ↦ f.f a
    carrier (x + y) = carrier x + carrier y := by
  let carrier : G → H := fun a ↦ f.f a
  change carrier (x + y) = carrier x + carrier y
  have h := ConcreteCategory.congr_hom f.h (FreeAbelianGroup.of x + FreeAbelianGroup.of y)
  change _ = carrier (((comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of G)).a
    (FreeAbelianGroup.of x + FreeAbelianGroup.of y)) at h
  rw [comparison_action, map_add, FreeAbelianGroup.lift_apply_of,
    FreeAbelianGroup.lift_apply_of] at h
  rw [← h]
  change ((comparison AddCommGrpCat.adj).obj (AddCommGrpCat.of H)).a
    (FreeAbelianGroup.map carrier (FreeAbelianGroup.of x + FreeAbelianGroup.of y)) = _
  rw [comparison_action, map_add, FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply,
    map_add, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]

/-- The original algebra morphism of reduction modulo two has no algebra section,
although every evaluated simplicial bar component has one. -/
theorem modTwoHom_not_splitEpi_and_emHomDegree_splitEpi :
    ¬ Nonempty (SplitEpi modTwoHom) ∧ ∀ n, Nonempty (SplitEpi (emHomDegree modTwoHom n)) := by
  refine ⟨?_, fun n ↦ ⟨emHomDegreeSplitEpi modTwoHom residueSection residueSection_comp n⟩⟩
  rintro ⟨s⟩
  let carrier : ZMod 2 → ℤ := fun x ↦ s.section_.f x
  have hz : carrier (0 + 0) = carrier 0 + carrier 0 := comparison_hom_add s.section_ 0 0
  rw [zero_add] at hz
  have h0 : carrier 0 = 0 := by omega
  have h1 : carrier (1 + 1) = carrier 1 + carrier 1 := comparison_hom_add s.section_ 1 1
  rw [show (1 : ZMod 2) + 1 = 0 by decide, h0] at h1
  have hone : carrier 1 = 0 := by omega
  have h := ConcreteCategory.congr_hom (congrArg Algebra.Hom.f s.id) (1 : ZMod 2)
  change (carrier 1 : ZMod 2) = 1 at h
  rw [hone, Int.cast_zero] at h
  exact zero_ne_one h

end AdditiveBar
end CategoryTheory.Monad
