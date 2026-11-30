/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.BarResolution
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# A left extra degeneracy after the right adjoint

For L : D ⥤ C left adjoint to U : C ⥤ D, the actual augmented bar of the induced comonad
has a native left extra degeneracy after U. The unit cancels the outer counit, while unit
naturality gives all positive face and degeneracy identities. The bar diagram and its
reversed insertion convention are retained. No contraction in C, projectivity, exactness
or quasi-isomorphism is an input.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Comonad
open scoped Simplicial

universe uC vC uD vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {L : D ⥤ C} {U : C ⥤ D}

-- Recursive insertion at the actual outer end of the right-associated comonad powers.
/-- The adjunction unit inserts the outer factor on the actual right-associated comonad powers,
after applying the right adjoint. No section in the original category is required. -/
def powerUnitInsertion (adj : L ⊣ U) : (n : ℕ) → (Y : C) →
    (U.obj ((comonadPow adj.toComonad (n + 1)).obj Y) ⟶
      U.obj ((comonadPow adj.toComonad (n + 2)).obj Y))
  | 0, Y => adj.unit.app (U.obj (adj.toComonad.obj Y))
  | n + 1, Y => powerUnitInsertion adj n (adj.toComonad.obj Y)

/-- Unit insertion commutes with maps of the base object through the comonad powers. -/
theorem powerUnitInsertion_naturality (adj : L ⊣ U) (n : ℕ) {Y Z : C} (f : Y ⟶ Z) :
    powerUnitInsertion adj n Y ≫ U.map ((comonadPow adj.toComonad (n + 2)).map f) =
      U.map ((comonadPow adj.toComonad (n + 1)).map f) ≫ powerUnitInsertion adj n Z := by
  induction n generalizing Y Z with
  | zero => exact adj.unit_naturality (U.map (adj.toComonad.map f))
  | succ n ih => exact ih (adj.toComonad.map f)

private theorem epsilon_castSucc (adj : L ⊣ U) (n : ℕ) (Y : C) (i : Fin (n + 1)) :
    cobarEpsilonAtPos adj.toComonad (n + 1) i.castSucc Y =
      cobarEpsilonAtPos adj.toComonad n i (adj.toComonad.obj Y) := by
  simp only [cobarEpsilonAtPos, Fin.rev_castSucc]
  rfl
private theorem epsilon_last (adj : L ⊣ U) (n : ℕ) (Y : C) :
    cobarEpsilonAtPos adj.toComonad (n + 1) (Fin.last (n + 1)) Y =
      (comonadPow adj.toComonad (n + 1)).map (adj.toComonad.ε.app Y) := by
  simp only [cobarEpsilonAtPos, Fin.rev_last]
  rfl
private theorem delta_castSucc (adj : L ⊣ U) (n : ℕ) (Y : C) (i : Fin n) :
    cobarDeltaAtPos adj.toComonad (n + 1) i.castSucc Y =
      cobarDeltaAtPos adj.toComonad n i (adj.toComonad.obj Y) := by
  simp only [cobarDeltaAtPos, Fin.rev_castSucc]
  rfl
private theorem delta_last (adj : L ⊣ U) (n : ℕ) (Y : C) :
    cobarDeltaAtPos adj.toComonad (n + 1) (Fin.last n) Y =
      (comonadPow adj.toComonad n).map (adj.toComonad.δ.app Y) := by
  simp only [cobarDeltaAtPos, Fin.rev_last]
  rfl

/-- The outer counit cancels the unit insertion after the right adjoint. -/
theorem powerUnitInsertion_first_face (adj : L ⊣ U) (n : ℕ) (Y : C) :
    powerUnitInsertion adj n Y ≫ U.map (cobarEpsilonAtPos adj.toComonad (n + 1) 0 Y) =
      𝟙 (U.obj ((comonadPow adj.toComonad (n + 1)).obj Y)) := by
  induction n generalizing Y with
  | zero =>
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, epsilon_castSucc]
    exact adj.right_triangle_components (adj.toComonad.obj Y)
  | succ n ih =>
    rw [show (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc from rfl,
      epsilon_castSucc]
    exact ih (adj.toComonad.obj Y)

private theorem powerUnitInsertion_last_face (adj : L ⊣ U) (n : ℕ) (Y : C) :
    powerUnitInsertion adj (n + 1) Y ≫
      U.map (cobarEpsilonAtPos adj.toComonad (n + 2) (Fin.last (n + 2)) Y) =
      U.map (cobarEpsilonAtPos adj.toComonad (n + 1) (Fin.last (n + 1)) Y) ≫
        powerUnitInsertion adj n Y := by
  rw [epsilon_last, epsilon_last]
  exact powerUnitInsertion_naturality adj n (adj.toComonad.ε.app Y)

/-- Unit insertion intertwines every positive face of the actual reversed insertion indexing. -/
theorem powerUnitInsertion_face (adj : L ⊣ U) (n : ℕ) (Y : C) (i : Fin (n + 2)) :
    powerUnitInsertion adj (n + 1) Y ≫ U.map (cobarEpsilonAtPos adj.toComonad (n + 2) i.succ Y) =
      U.map (cobarEpsilonAtPos adj.toComonad (n + 1) i Y) ≫ powerUnitInsertion adj n Y := by
  induction n generalizing Y with
  | zero =>
    refine Fin.lastCases (powerUnitInsertion_last_face adj 0 Y) (fun j => ?_) i
    rw [show j.castSucc.succ = j.succ.castSucc from rfl, epsilon_castSucc, epsilon_castSucc]
    have hj : j = 0 := Fin.eq_zero j
    subst j
    exact adj.unit_naturality (U.map (adj.toComonad.ε.app (adj.toComonad.obj Y)))
  | succ n ih =>
    refine Fin.lastCases (powerUnitInsertion_last_face adj (n + 1) Y) (fun j => ?_) i
    rw [show j.castSucc.succ = j.succ.castSucc from rfl, epsilon_castSucc, epsilon_castSucc]
    exact ih (adj.toComonad.obj Y) j

private theorem powerUnitInsertion_last_degeneracy (adj : L ⊣ U) (n : ℕ) (Y : C) :
    powerUnitInsertion adj n Y ≫
      U.map (cobarDeltaAtPos adj.toComonad (n + 2) (Fin.last (n + 1)) Y) =
      U.map (cobarDeltaAtPos adj.toComonad (n + 1) (Fin.last n) Y) ≫
        powerUnitInsertion adj (n + 1) Y := by
  rw [delta_last, delta_last]
  cases n with
  | zero => exact adj.unit_naturality (U.map (adj.toComonad.δ.app Y))
  | succ n => exact powerUnitInsertion_naturality adj n (adj.toComonad.δ.app Y)

/-- Unit insertion intertwines every ordinary degeneracy, with its native successor index. -/
theorem powerUnitInsertion_degeneracy (adj : L ⊣ U) (n : ℕ) (Y : C) (i : Fin (n + 1)) :
    powerUnitInsertion adj n Y ≫ U.map (cobarDeltaAtPos adj.toComonad (n + 2) i.succ Y) =
      U.map (cobarDeltaAtPos adj.toComonad (n + 1) i Y) ≫ powerUnitInsertion adj (n + 1) Y := by
  induction n generalizing Y with
  | zero =>
    refine Fin.lastCases (powerUnitInsertion_last_degeneracy adj 0 Y) (fun j => Fin.elim0 j) i
  | succ n ih =>
    refine Fin.lastCases (powerUnitInsertion_last_degeneracy adj (n + 1) Y) (fun j => ?_) i
    rw [show j.castSucc.succ = j.succ.castSucc from rfl, delta_castSucc, delta_castSucc]
    exact ih (adj.toComonad.obj Y) j

/-- The actual adjunction bar has a native left extra degeneracy after its right adjoint.
Only the adjunction and category structures are used; the augmentation target is arbitrary. -/
def resolutionExtraDegeneracy (adj : L ⊣ U) (M : C) :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering C D).obj U).obj
        (resolutionAugmented adj.toComonad M)) where
  s' := adj.unit.app (U.obj M)
  s n := powerUnitInsertion adj n M
  s'_comp_ε := by
    change adj.unit.app (U.obj M) ≫
      (U.map ((resolutionAugmented adj.toComonad M).hom.app (op ⦋0⦌)) ≫ 𝟙 _) = 𝟙 _
    rw [Category.comp_id, resolutionAugmented_hom_zero]
    exact adj.right_triangle_components M
  s₀_comp_δ₁ := by
    let B := resolutionBar adj.toComonad M
    have hFace := congrArg (fun d : B.obj (op ⦋1⦌) ⟶ B.obj (op ⦋0⦌) => U.map d)
      (resolutionBar_face_one_degree_one adj.toComonad M)
    have hComp := congrArg (fun d : U.obj (B.obj (op ⦋1⦌)) ⟶ U.obj (B.obj (op ⦋0⦌)) =>
      (powerUnitInsertion adj 0 M : U.obj (B.obj (op ⦋0⦌)) ⟶
        U.obj (B.obj (op ⦋1⦌))) ≫ d) hFace
    have hAug : (((SimplicialObject.Augmented.whiskering C D).obj U).obj
        (resolutionAugmented adj.toComonad M)).hom.app (op ⦋0⦌) =
      U.map (adj.toComonad.ε.app M) := by
      change U.map ((resolutionAugmented adj.toComonad M).hom.app (op ⦋0⦌)) ≫ 𝟙 _ = _
      exact (Category.comp_id _).trans
        (congrArg (fun a : B.obj (op ⦋0⦌) ⟶ M => U.map a)
          (resolutionAugmented_hom_zero adj.toComonad M))
    have hAugComp := congrArg (fun a : U.obj (B.obj (op ⦋0⦌)) ⟶ U.obj M =>
      a ≫ adj.unit.app (U.obj M)) hAug
    exact hComp.trans ((adj.unit_naturality (U.map (adj.toComonad.ε.app M))).trans
      hAugComp.symm)
  s_comp_δ₀ n := by
    let B := resolutionBar adj.toComonad M
    have hFace := congrArg (fun d : B.obj (op ⦋n + 1⦌) ⟶ B.obj (op ⦋n⦌) => U.map d)
      (resolutionBar_map_δ_op adj.toComonad M (0 : Fin (n + 2)))
    have hComp := congrArg (fun d : U.obj (B.obj (op ⦋n + 1⦌)) ⟶ U.obj (B.obj (op ⦋n⦌)) =>
      (powerUnitInsertion adj n M : U.obj (B.obj (op ⦋n⦌)) ⟶
        U.obj (B.obj (op ⦋n + 1⦌))) ≫ d) hFace
    exact hComp.trans (powerUnitInsertion_first_face adj n M)
  s_comp_δ n i := by
    let B := resolutionBar adj.toComonad M
    have hNext := congrArg (fun d : B.obj (op ⦋n + 2⦌) ⟶ B.obj (op ⦋n + 1⦌) => U.map d)
      (resolutionBar_map_δ_op adj.toComonad M i.succ)
    have hPrev := congrArg (fun d : B.obj (op ⦋n + 1⦌) ⟶ B.obj (op ⦋n⦌) => U.map d)
      (resolutionBar_map_δ_op adj.toComonad M i)
    have hLeft := congrArg (fun d : U.obj (B.obj (op ⦋n + 2⦌)) ⟶
        U.obj (B.obj (op ⦋n + 1⦌)) =>
      (powerUnitInsertion adj (n + 1) M : U.obj (B.obj (op ⦋n + 1⦌)) ⟶
        U.obj (B.obj (op ⦋n + 2⦌))) ≫ d) hNext
    have hRight := congrArg (fun d : U.obj (B.obj (op ⦋n + 1⦌)) ⟶
        U.obj (B.obj (op ⦋n⦌)) => d ≫
      (powerUnitInsertion adj n M : U.obj (B.obj (op ⦋n⦌)) ⟶
        U.obj (B.obj (op ⦋n + 1⦌)))) hPrev
    exact hLeft.trans ((powerUnitInsertion_face adj n M i).trans hRight.symm)
  s_comp_σ n i := by
    let B := resolutionBar adj.toComonad M
    have hNext := congrArg (fun d : B.obj (op ⦋n + 1⦌) ⟶ B.obj (op ⦋n + 2⦌) => U.map d)
      (resolutionBar_map_σ_op adj.toComonad M i.succ)
    have hPrev := congrArg (fun d : B.obj (op ⦋n⦌) ⟶ B.obj (op ⦋n + 1⦌) => U.map d)
      (resolutionBar_map_σ_op adj.toComonad M i)
    have hLeft := congrArg (fun d : U.obj (B.obj (op ⦋n + 1⦌)) ⟶
        U.obj (B.obj (op ⦋n + 2⦌)) =>
      (powerUnitInsertion adj n M : U.obj (B.obj (op ⦋n⦌)) ⟶
        U.obj (B.obj (op ⦋n + 1⦌))) ≫ d) hNext
    have hRight := congrArg (fun d : U.obj (B.obj (op ⦋n⦌)) ⟶
        U.obj (B.obj (op ⦋n + 1⦌)) => d ≫
      (powerUnitInsertion adj (n + 1) M : U.obj (B.obj (op ⦋n + 1⦌)) ⟶
        U.obj (B.obj (op ⦋n + 2⦌)))) hPrev
    exact hLeft.trans ((powerUnitInsertion_degeneracy adj n M i).trans hRight.symm)

/-- The degree-zero augmentation section is the adjunction unit at U(M). -/
@[simp]
theorem resolutionExtraDegeneracy_s' (adj : L ⊣ U) (M : C) :
    (resolutionExtraDegeneracy adj M).s' = adj.unit.app (U.obj M) := rfl

/-- The degree-n extra degeneracy is the unit insertion on the actual power objects. -/
@[simp]
theorem resolutionExtraDegeneracy_s (adj : L ⊣ U) (M : C) (n : ℕ) :
    (resolutionExtraDegeneracy adj M).s n = powerUnitInsertion adj n M := rfl

end CategoryTheory.Adjunction

end
