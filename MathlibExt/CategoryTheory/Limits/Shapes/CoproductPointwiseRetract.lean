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

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Coproducts of pointwise retracts

A pointwise retract of a family with a coproduct has a coproduct in an
idempotent complete category. The construction splits the corresponding
idempotent on the original coproduct and retains its actual coprojections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe u v w

variable {C : Type u} [Category.{v} C] [IsIdempotentComplete C]
  {I : Type w}

/-- Coproduct existence passes to a pointwise retract of its actual family. -/
theorem hasCoproduct_of_pointwiseRetract (F G : I → C)
    (i : ∀ j, G j ⟶ F j) (r : ∀ j, F j ⟶ G j)
    (hr : ∀ j, i j ≫ r j = 𝟙 (G j)) [HasCoproduct F] : HasCoproduct G := by
  classical
  let P : ∐ F ⟶ ∐ F := Sigma.desc (fun j => r j ≫ i j ≫ Sigma.ι F j)
  have hP (j : I) : Sigma.ι F j ≫ P = r j ≫ i j ≫ Sigma.ι F j :=
    Sigma.ι_desc _ j
  have stable (T : C) (g : ∀ j, G j ⟶ T) :
      P ≫ Sigma.desc (fun j => r j ≫ g j) = Sigma.desc (fun j => r j ≫ g j) := by
    apply Sigma.hom_ext
    intro j
    calc
      Sigma.ι F j ≫ (P ≫ Sigma.desc (fun j => r j ≫ g j)) =
          (r j ≫ i j ≫ Sigma.ι F j) ≫ Sigma.desc (fun j => r j ≫ g j) := by
            rw [← Category.assoc, hP]
      _ = r j ≫ (i j ≫ (Sigma.ι F j ≫ Sigma.desc (fun j => r j ≫ g j))) := by
            simp only [Category.assoc]
      _ = r j ≫ (i j ≫ (r j ≫ g j)) := by rw [Sigma.ι_desc]
      _ = r j ≫ g j := by rw [← Category.assoc (i j), hr, Category.id_comp]
      _ = Sigma.ι F j ≫ Sigma.desc (fun j => r j ≫ g j) :=
        (Sigma.ι_comp_desc (fun j => r j ≫ g j) j).symm
  have hPP : P ≫ P = P := by
    simpa only [P] using stable (∐ F) (fun j => i j ≫ Sigma.ι F j)
  obtain ⟨Y, m, q, hmq, hqm⟩ := IsIdempotentComplete.idempotents_split (∐ F) P hPP
  have hPq : P ≫ q = q := by rw [← hqm, Category.assoc, hmq, Category.comp_id]
  refine HasColimit.mk
    { cocone := Cofan.mk Y (fun j => i j ≫ Sigma.ι F j ≫ q)
      isColimit := ?_ }
  refine
    { desc := fun s => m ≫ Sigma.desc (fun j => r j ≫ s.ι.app ⟨j⟩)
      fac := ?_
      uniq := ?_ }
  · rintro s ⟨j⟩
    change (i j ≫ Sigma.ι F j ≫ q) ≫
      (m ≫ Sigma.desc (fun j => r j ≫ s.ι.app ⟨j⟩)) = s.ι.app ⟨j⟩
    calc
      (i j ≫ Sigma.ι F j ≫ q) ≫
          (m ≫ Sigma.desc (fun j => r j ≫ s.ι.app ⟨j⟩)) =
        i j ≫ (Sigma.ι F j ≫ ((q ≫ m) ≫
          Sigma.desc (fun j => r j ≫ s.ι.app ⟨j⟩))) := by simp only [Category.assoc]
      _ = i j ≫ (Sigma.ι F j ≫ (P ≫
          Sigma.desc (fun j => r j ≫ s.ι.app ⟨j⟩))) := by rw [hqm]
      _ = i j ≫ (Sigma.ι F j ≫ Sigma.desc (fun j => r j ≫ s.ι.app ⟨j⟩)) := by
            rw [stable]
      _ = i j ≫ (r j ≫ s.ι.app ⟨j⟩) := by rw [Sigma.ι_desc]
      _ = s.ι.app ⟨j⟩ := by rw [← Category.assoc, hr, Category.id_comp]
  · intro s u hu
    have hqu : q ≫ u = Sigma.desc (fun j => r j ≫ s.ι.app ⟨j⟩) := by
      apply Sigma.hom_ext
      intro j
      have hj := hu ⟨j⟩
      change (i j ≫ Sigma.ι F j ≫ q) ≫ u = s.ι.app ⟨j⟩ at hj
      calc
        Sigma.ι F j ≫ (q ≫ u) = Sigma.ι F j ≫ ((P ≫ q) ≫ u) := by rw [hPq]
        _ = (Sigma.ι F j ≫ P) ≫ (q ≫ u) := by simp only [Category.assoc]
        _ = (r j ≫ i j ≫ Sigma.ι F j) ≫ (q ≫ u) := by rw [hP]
        _ = r j ≫ ((i j ≫ Sigma.ι F j ≫ q) ≫ u) := by simp only [Category.assoc]
        _ = r j ≫ s.ι.app ⟨j⟩ := by rw [hj]
        _ = Sigma.ι F j ≫ Sigma.desc (fun j => r j ≫ s.ι.app ⟨j⟩) :=
              (Sigma.ι_comp_desc (fun j => r j ≫ s.ι.app ⟨j⟩) j).symm
    calc
      u = (m ≫ q) ≫ u := by rw [hmq, Category.id_comp]
      _ = m ≫ (q ≫ u) := Category.assoc _ _ _
      _ = m ≫ Sigma.desc (fun j => r j ≫ s.ι.app ⟨j⟩) := by rw [hqu]

end CategoryTheory.Limits
