/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.AutomorphismWeightedCopies

open SimpleGraph SimpleGraph.WeightedCopies

-- All the symmetries of an edgeless graph are counted, not quotiented out.
example : markedCount (⊥ : SimpleGraph (Fin 4)) ⊥ = 24 := by
  classical
  rw [markedCount_eq, ite_eq_left ⟨RelIso.refl _⟩]; decide

-- Different symmetric graphs give twice the factorial, even though each has one labelled copy.
example : markedCount (⊤ : SimpleGraph (Fin 3)) ⊥ = 12 := by
  classical
  have no : ¬ Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 3))) := by
    rintro ⟨e⟩
    have ed : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    exact e.map_rel_iff.mpr ed
  rw [markedCount_eq, ite_eq_right no]; decide

-- The empty graph on zero vertices has precisely one automorphism.
example : markedCount (⊥ : SimpleGraph (Fin 0)) ⊥ = 1 := by
  classical
  rw [markedCount_eq, ite_eq_left ⟨RelIso.refl _⟩]; decide
