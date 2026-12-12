/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicBarConstruction

/-! # Generator checks for the cyclic bar of a DG algebra -/

open CategoryTheory MonoidalCategory
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open WantedExt.AlgebraicGeometry.DGCyclicBarModelsWanted

universe u
variable {k : Type u} [CommRing k] (A : DGAlgebra k)

-- In degree one the two faces differ by the Koszul swap, even for a noncommutative algebra.
example : (dg_cyclic_bar_model k A).simplicial.δ (Fin.last 1) ≫
    ((dg_cyclic_bar_model k A).termIso 0).hom =
    ((dg_cyclic_bar_model k A).termIso 1).hom ≫ (cyclicRotation A.X 1).hom ≫
      (α_ A.X A.X (tensorPower A.X 0)).inv ≫
        (MonObj.mul (X := A.X) ▷ tensorPower A.X 0) := by
  rw [(dg_cyclic_bar_model k A).face_eq]
  simp only [barFace, Fin.lastCases_last, internalFace, tensorHom_id, Category.assoc]

-- Inserting the last unit and then taking the wraparound face fixes the tensor word.
example (n : ℕ) : barDegeneracy A n (Fin.last n) ≫ barFace A n (Fin.last (n + 1)) = 𝟙 _ := by
  let B := dg_cyclic_bar_model k A
  apply (cancel_epi (B.termIso n).hom).1
  rw [← Category.assoc, ← B.degeneracy_eq, Category.assoc, ← B.face_eq, ← Category.assoc]
  have h := B.simplicial.δ_comp_σ_succ (i := Fin.last n)
  simpa using congrArg (· ≫ (B.termIso n).hom) h
