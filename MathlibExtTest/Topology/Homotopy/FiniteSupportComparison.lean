/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.FiniteSupportComparison
import Mathlib.Tactic

noncomputable section
open Set Function Filter Topology HomotopyGroup WeakProduct

-- The bijective continuous identity does not even induce a surjection on based π₁.
example :
    let T := fun _ : ℕ ↦ UnitAddCircle
    let b := fun _ : ℕ ↦ (0 : UnitAddCircle)
    Bijective (forgetTopology T b) ∧
      ¬Surjective (mapOfEqMonoidHom (N := Fin 1) (forgetTopology T b) (forget_base T b)) := by
  intro T b; obtain ⟨e, _, _, obstruction⟩ := circle_windings
  exact ⟨forget_bijective T b, fun sur ↦ obstruction (sur _)⟩

-- An index type of any cardinality is allowed in the injectivity statement.
example {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] [∀ i, T1Space (X i)]
    (b : ∀ i, X i) (k : ℕ) :
    Injective (mapOfEqMonoidHom (N := Fin (k + 1)) (forgetTopology X b) (forget_base X b)) :=
  forget_injective X b k

end
