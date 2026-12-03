/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.BareStrictBar
public import MathlibExt.CategoryTheory.Monad.MonoidalBar
public import MathlibExt.CategoryTheory.Monad.BarFunctorial

/-!
# The original monoidal bar of two bimodule carriers

Both original endpoint actions construct the actual right and point-valued
left monadic modules. Their original morphisms construct the full two-variable
monoidal-bar functor. The output retains every simplex operator, every
coefficient map and the original tensor order, without a model, cofibrancy
or weak-equivalence hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace Bimod.BareBarMonoidalCoefficients

open CategoryTheory MonoidalCategory Opposite MonObj
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (A B D : Mon C)

/-- Convert the original inverse-associator right-action law into the
whole associator form used by the original monoidal-bar constructor. -/
theorem rightAssociative (N : Bimod A B) :
    (α_ N.X B.X B.X).hom ≫ (N.X ◁ μ[B.X]) ≫ N.actRight =
      (N.actRight ▷ B.X) ≫ N.actRight := by
  rw [N.right_assoc, Iso.hom_inv_id_assoc]

/-- The original first bimodule gives the actual ordinary right monadic module. -/
def rightAction (N : Bimod A B) : Monad.RightModule (Monad.tensorMonad B.X) C :=
  Monad.rightModuleOfRightAction N.X B.X N.actRight N.actRight_one
    (rightAssociative A B N)

/-- The original last bimodule gives its actual left action on the carrier. -/
@[instance_reducible]
def leftModObj (M : Bimod B D) : ModObj B.X M.X where
  smul := M.actLeft
  one_smul := M.one_actLeft
  mul_smul := M.left_assoc

/-- The actual point-valued left module uses the original last-factor action. -/
def leftPoint (M : Bimod B D) :
    Monad.LeftModule (Discrete PUnit.{1}) (Monad.tensorMonad B.X) := by
  letI : ModObj B.X M.X := leftModObj B D M
  exact Monad.leftPointModule B.X M.X

/-- Every original first bimodule map is retained in the actual right-module map. -/
def rightMap {N N' : Bimod A B} (f : N ⟶ N') :
    rightAction A B N ⟶ rightAction A B N' :=
  Monad.rightModuleHomOfRightComp f.hom f.right_act_hom.symm
    (h_one := N.actRight_one) (h_assoc := rightAssociative A B N)
    (h_one' := N'.actRight_one) (h_assoc' := rightAssociative A B N')

/-- Every original last bimodule map is retained in the actual point-module map. -/
def leftMap {M M' : Bimod B D} (g : M ⟶ M') :
    leftPoint B D M ⟶ leftPoint B D M' where
  f :=
    { app := fun _ => g.hom
      naturality := fun _ _ _ => by
        change (𝟙 M.X) ≫ g.hom = g.hom ≫ 𝟙 M'.X
        rw [Category.id_comp, Category.comp_id] }
  h := by
    apply NatTrans.ext
    funext p
    change (B.X ◁ g.hom) ≫ M'.actLeft = M.actLeft ≫ g.hom
    exact g.left_act_hom.symm

/-- The original first module, including all original maps, forms a genuine functor. -/
def rightFunctor : Bimod A B ⥤ Monad.RightModule (Monad.tensorMonad B.X) C where
  obj := rightAction A B
  map := rightMap A B
  map_id N := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext X
    change (𝟙 N.X) ▷ X = 𝟙 (N.X ⊗ X)
    exact id_whiskerRight N.X X
  map_comp f g := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext X
    change (f.hom ≫ g.hom) ▷ X = (f.hom ▷ X) ≫ (g.hom ▷ X)
    exact comp_whiskerRight f.hom g.hom X

/-- The original last module and all original maps form the actual point-module functor. -/
def leftFunctor : Bimod B D ⥤ Monad.LeftModule (Discrete PUnit.{1})
    (Monad.tensorMonad B.X) where
  obj := leftPoint B D
  map := leftMap B D
  map_id M := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext p
    rfl
  map_comp f g := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext p
    rfl

/-- Evaluate the original point-valued two-sided bar without altering any simplex map. -/
def barFunctor : Bimod A B × Bimod B D ⥤ SimplicialObject C :=
  ((rightFunctor A B).prod (leftFunctor B D)) ⋙
    Monad.twoSidedBarFunctor (Monad.tensorMonad B.X) ⋙
      (Functor.whiskeringRight SimplexCategoryᵒᵖ (Discrete PUnit.{1} ⥤ C) C).obj
        ((evaluation (Discrete PUnit.{1}) C).obj ⟨PUnit.unit⟩)

/-- The original ordinary monoidal bar uses the same two actual bimodule carriers. -/
def bar (N : Bimod A B) (M : Bimod B D) : SimplicialObject C :=
  (barFunctor A B D).obj (N, M)

/-- Its complete degree-n term has the original first factor and actual tensor-monad power. -/
theorem bar_obj (N : Bimod A B) (M : Bimod B D) (n : ℕ) :
    (bar A B D N M).obj (op ⦋n⦌) =
      N.X ⊗ (Monad.monadPow (Monad.tensorMonad B.X) n).obj M.X := rfl

/-- Every actual simplex operator is the original evaluated monadic operator. -/
theorem bar_map (N : Bimod A B) (M : Bimod B D)
    {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) :
    (bar A B D N M).map f =
      ((Monad.twoSidedBar (Monad.tensorMonad B.X) (rightAction A B N)
        (leftPoint B D M)).map f).app ⟨PUnit.unit⟩ := rfl

/-- The complete two-coefficient map is the actual ordered tensor of both original maps. -/
theorem barFunctor_map_app {N N' : Bimod A B} {M M' : Bimod B D}
    (f : N ⟶ N') (g : M ⟶ M') (n : ℕ) :
    ((barFunctor A B D).map (X := (N, M)) (Y := (N', M')) (f, g)).app (op ⦋n⦌) =
      f.hom ⊗ₘ (Monad.monadPow (Monad.tensorMonad B.X) n).map g.hom := by
  change ((Monad.twoSidedBarHom (rightMap A B f) (leftMap B D g)).app
    (op ⦋n⦌)).app ⟨PUnit.unit⟩ = _
  rw [Monad.twoSidedBarHom_app_app_op_mk]
  change (N.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map g.hom) ≫
    (f.hom ▷ (Monad.monadPow (Monad.tensorMonad B.X) n).obj M'.X) = _
  exact (tensorHom_def' f.hom
    ((Monad.monadPow (Monad.tensorMonad B.X) n).map g.hom)).symm

/-- The first face is the complete original first-factor right action. -/
theorem first_face (N : Bimod A B) (M : Bimod B D) (n : ℕ) :
    (bar A B D N M).δ (0 : Fin (n + 2)) =
      Monad.rightActionPow (Monad.tensorMonad B.X) (rightAction A B N) n M.X := by
  rw [SimplicialObject.δ_def, bar_map, Monad.twoSidedBar_map_δ_op_app]
  exact Monad.barFaceApp_of_val_zero (by rfl)

/-- The last face is the original last-factor left action under every actual monad power. -/
theorem last_face (N : Bimod A B) (M : Bimod B D) (n : ℕ) :
    (bar A B D N M).δ (Fin.last (n + 1)) =
      N.X ◁ (Monad.monadPow (Monad.tensorMonad B.X) n).map M.actLeft := by
  rw [SimplicialObject.δ_def, bar_map, Monad.twoSidedBar_map_δ_op_app,
    Monad.barFaceApp_of_val_last (by rfl)]
  rfl

/-- Every public interior face is the original tensor-monad multiplication. -/
theorem interior_face (N : Bimod A B) (M : Bimod B D) (n : ℕ) (i : Fin n) :
    (bar A B D N M).δ i.succ.castSucc =
      N.X ◁ Monad.barMuAtPos (Monad.tensorMonad B.X) n i M.X := by
  rw [SimplicialObject.δ_def, bar_map, Monad.twoSidedBar_map_δ_op_app,
    Monad.barFaceApp_of_middle (by rfl)]
  rfl

/-- Every public degeneracy is the original tensor-monad unit insertion. -/
theorem degeneracy (N : Bimod A B) (M : Bimod B D) (n : ℕ) (i : Fin (n + 1)) :
    (bar A B D N M).σ i =
      N.X ◁ Monad.barEtaAtPos (Monad.tensorMonad B.X) n i M.X := by
  rw [SimplicialObject.σ_def, bar_map, Monad.twoSidedBar_map_σ_op_app]
  rfl

end Bimod.BareBarMonoidalCoefficients
