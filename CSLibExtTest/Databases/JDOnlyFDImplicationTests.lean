/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.MultivaluedDependencies

/-! # Functional implications of join dependencies alone -/

namespace Cslib.Databases.JDOnlyFDImplicationTests

private def splitJD : JD (Fin 2) := ⟨[{0}, {1}]⟩
private def splitJDs : Finset (JD (Fin 2)) := {splitJD}

private theorem splitJDs_cover : ∀ j ∈ splitJDs, j.IsOver (Finset.univ : Finset (Fin 2)) := by
  intro j hj
  have hj' : j = splitJD := Finset.mem_singleton.mp hj
  subst j
  change schemaUnion [{0}, {1}] = (Finset.univ : Finset (Fin 2))
  decide

private def nontrivialFD : FD (Fin 2) := ⟨{0}, {1}⟩
private def trivialFD : FD (Fin 2) := ⟨{0, 1}, {1}⟩

-- Splitting the schema into singleton projections does not imply 0 → 1.
example : ¬ ImpliesFD Bool Finset.univ ∅ splitJDs nontrivialFD := by
  intro h
  exact (by decide : ¬ nontrivialFD.rhs ⊆ nontrivialFD.lhs)
    ((impliesFD_jds_iff_rhs_subset (by decide : false ≠ true)
      splitJDs nontrivialFD splitJDs_cover).mp h)

-- A dependency with its right side in the left side still follows.
example : ImpliesFD Bool Finset.univ ∅ splitJDs trivialFD :=
  (impliesFD_jds_iff_rhs_subset (by decide : false ≠ true)
    splitJDs trivialFD splitJDs_cover).mpr (by decide)

end Cslib.Databases.JDOnlyFDImplicationTests
