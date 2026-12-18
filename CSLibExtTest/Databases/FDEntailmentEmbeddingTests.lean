/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FunctionalDependencies
import Mathlib.Data.Fintype.EquivFin

/-! # Functional dependency entailment under attribute embeddings -/

namespace Cslib.Databases.FDEntailmentEmbeddingTests

private def shift : Fin 3 ↪ Fin 4 :=
  ⟨Fin.succ, fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩

private def chain : Finset (FD (Fin 3)) := {⟨{0}, {1}⟩, ⟨{1}, {2}⟩}
private def goalFD : FD (Fin 3) := ⟨{0}, {2}⟩

-- Add an unused first column, shifting the old columns by one.
example : FD.mapAttrs shift goalFD = (⟨{1}, {3}⟩ : FD (Fin 4)) := by decide

-- A nontrivial transitive consequence persists after embedding the schema.
example : Entails (chain.image (FD.mapAttrs shift)) (FD.mapAttrs shift goalFD) := by
  apply (entails_mapAttrs_iff shift chain goalFD).mpr
  have h01 : Derives chain ⟨{0}, {1}⟩ := Derives.mem (by decide)
  have h12 : Derives chain ⟨{1}, {2}⟩ := Derives.mem (by decide)
  exact derives_iff_entails.mp (Derives.trans h01 h12)

-- Adding the unused column cannot make the same FD follow from no dependencies.
example : ¬ Entails ((∅ : Finset (FD (Fin 3))).image (FD.mapAttrs shift))
    (FD.mapAttrs shift goalFD) := by
  intro h
  have hder := derives_iff_entails.mpr ((entails_mapAttrs_iff shift ∅ goalFD).mp h)
  have hclosure : goalFD.rhs ⊆ attrClosure (∅ : Finset (FD (Fin 3))) goalFD.lhs :=
    derives_iff_subset_attrClosure.mp hder
  exact (by decide : ¬ goalFD.rhs ⊆ attrClosure (∅ : Finset (FD (Fin 3))) goalFD.lhs) hclosure

end Cslib.Databases.FDEntailmentEmbeddingTests
