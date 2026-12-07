/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMFreeRightExtraDegeneracy

/-!
# Right extra degeneracies on evaluated bars of algebra retracts

The split algebra arrows induce split augmented simplicial arrows on the evaluated bars.
Compose the free right extra degeneracy with these arrows on either side. Each defining
identity uses the extra degeneracy once and hence only needs the composite on the retract
to be the identity.
-/

public noncomputable section

open CategoryTheory Category Opposite SimplicialObject.Augmented
open scoped Simplicial

namespace CategoryTheory.Monad

universe v u

private def rightExtraOnRetract {C : Type u} [Category.{v} C]
    {X Y : SimplicialObject.Augmented C}
    (i : X ⟶ Y) (p : Y ⟶ X) (h : i ≫ p = 𝟙 X) (ed : RightExtraDegeneracy Y) :
    RightExtraDegeneracy X := by
  have hp : i.right ≫ p.right = 𝟙 X.right :=
    congrArg (fun f : X ⟶ X ↦ f.right) h
  have hl (n : ℕ) : i.left.app (op ⦋n⦌) ≫ p.left.app (op ⦋n⦌) = 𝟙 (X.left _⦋n⦌) :=
    congrArg (fun f : X ⟶ X ↦ f.left.app (op ⦋n⦌)) h
  have aug {U V : SimplicialObject.Augmented C} (f : U ⟶ V) :
      f.left.app (op ⦋0⦌) ≫ V.hom.app (op ⦋0⦌) =
        U.hom.app (op ⦋0⦌) ≫ f.right := w₀ f
  have pd (n : ℕ) (j : Fin (n + 2)) :
      p.left.app (op ⦋n + 1⦌) ≫ X.left.δ j = Y.left.δ j ≫ p.left.app (op ⦋n⦌) :=
    (SimplicialObject.δ_naturality p.left j).symm
  have ps (n : ℕ) (j : Fin (n + 1)) :
      p.left.app (op ⦋n⦌) ≫ X.left.σ j = Y.left.σ j ≫ p.left.app (op ⦋n + 1⦌) :=
    (SimplicialObject.σ_naturality p.left j).symm
  refine
    { s' := i.right ≫ ed.s' ≫ p.left.app (op ⦋0⦌)
      s := fun n ↦ i.left.app (op ⦋n⦌) ≫ ed.s n ≫ p.left.app (op ⦋n + 1⦌)
      s'_comp_ε := ?_
      s₀_comp_δ₀ := ?_
      s_comp_δ_last := ?_
      s_comp_δ := ?_
      s_comp_σ := ?_ }
  · simp only [Category.assoc]
    rw [aug p, ed.s'_comp_ε_assoc, hp]
  · simp only [Category.assoc]
    rw [pd 0, ed.s₀_comp_δ₀_assoc, reassoc_of% (aug i)]
  · intro n
    simp only [Category.assoc]
    rw [pd n, ed.s_comp_δ_last_assoc, hl n]
  · intro n j
    simp only [Category.assoc]
    rw [pd (n + 1), ed.s_comp_δ_assoc, SimplicialObject.δ_naturality_assoc i.left]
  · intro n j
    simp only [Category.assoc]
    rw [ps (n + 1), ed.s_comp_σ_assoc, SimplicialObject.σ_naturality_assoc i.left]

variable {C : Type u} [Category.{v} C] {T : Monad C} {X : C} {A : T.Algebra}

local notation "evalBarMap" => (whiskeringObj _ _ (emEvalAlgebra (T := T)))

/-- An algebra retract of the free algebra on `X` has a right extra degeneracy on its
original evaluated augmented bar. The section and higher maps use the actual evaluated
bar maps of `i` and `p`. -/
def emEvaluatedRetractRightExtraDegeneracy
    (i : A ⟶ T.free.obj X) (p : T.free.obj X ⟶ A) (h : i ≫ p = 𝟙 A) :
    RightExtraDegeneracy (emEvaluatedAugmented A) :=
  rightExtraOnRetract ((evalBarMap).map (emHom i)) ((evalBarMap).map (emHom p))
    (by
      change (evalBarMap).map (emHom i) ≫ (evalBarMap).map (emHom p) =
        𝟙 ((evalBarMap).obj (emAugmented A))
      rw [← Functor.map_comp, emHom_comp, h, emHom_id, Functor.map_id])
    (emEvaluatedFreeRightExtraDegeneracy X)

/-- The section uses the point map of the inclusion and the degree-zero map of the retraction. -/
theorem emEvaluatedRetractRightExtraDegeneracy_s'
    (i : A ⟶ T.free.obj X) (p : T.free.obj X ⟶ A) (h : i ≫ p = 𝟙 A) :
    (emEvaluatedRetractRightExtraDegeneracy i p h).s' =
      point.map ((evalBarMap).map (emHom i)) ≫ (emEvaluatedFreeRightExtraDegeneracy X).s' ≫
      (drop.map ((evalBarMap).map (emHom p))).app (op ⦋0⦌) := by
  unfold emEvaluatedRetractRightExtraDegeneracy rightExtraOnRetract
  rfl

/-- The degree `n` map inserts on the free bar between the degree `n` inclusion and the
degree `n+1` retraction. -/
theorem emEvaluatedRetractRightExtraDegeneracy_s
    (i : A ⟶ T.free.obj X) (p : T.free.obj X ⟶ A) (h : i ≫ p = 𝟙 A) (n : ℕ) :
    (emEvaluatedRetractRightExtraDegeneracy i p h).s n =
      (drop.map ((evalBarMap).map (emHom i))).app (op ⦋n⦌) ≫
      (emEvaluatedFreeRightExtraDegeneracy X).s n ≫
      (drop.map ((evalBarMap).map (emHom p))).app (op ⦋n + 1⦌) := by
  unfold emEvaluatedRetractRightExtraDegeneracy rightExtraOnRetract
  rfl

end CategoryTheory.Monad
