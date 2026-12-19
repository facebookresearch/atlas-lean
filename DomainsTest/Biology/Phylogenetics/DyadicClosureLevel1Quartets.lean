/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.DyadicClosureLevel1Quartets
import Mathlib.Data.Fin.VecNotation

/-!
# Dyadic inference on two joined four-cycles

Subdivide the central bridge by the root to orient the two cycles away from it. On the left
four-cycle, in cyclic order starting at the bridge, the three remaining vertices carry the
cherry `1,2`, the leaf `0` below the reticulation, and the cherry `3,4`. On the right they
carry the cherry `6,7`, the leaf `5` below the reticulation, and the cherry `8,9`. All leaves
in either half are three edges from that half's bridge vertex. Thus the smallest-index tie
break picks `0` and `5` across the bridge; the bridge quartet instead uses its neighboring
ports, `13|68`. The other four nontrivial cut-edges each separate a cherry, and each cycle
contributes just one circular profile. Each displayed tree retains the central bridge, so displays
`01|56`. The test below checks that this profile cannot be derived from those seven inputs.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.QuartetInference

open Domains.Biology.Phylogenetics.QuartetInference

/-- The seven profiles for two joined four-cycles with one reticulation leaf and two neighboring
cherries on each side, with taxa indexed and ties broken as described above.
Sources: Frohn et al., doi:10.1007/s00026-026-00830-0, Def. 3.4, specialized here. -/
def seeds : Finset (ProfileData (Fin 10)) :=
  {cycleProfile 5 1 0 3, cycleProfile 0 6 5 8, treeProfile 1 3 6 8,
   treeProfile 1 2 0 5, treeProfile 3 4 0 5, treeProfile 6 7 0 5, treeProfile 8 9 0 5}

private def regions : Fin 3 → Finset (Fin 10) :=
  ![{0, 1, 2, 3, 4, 5}, {5, 6, 7, 8, 9, 0}, {1, 3, 6, 8}]

private instance (p : ProfileData (Fin 10)) (s : Finset (Fin 10)) : Decidable (Within p s) := by
  unfold Within
  infer_instance

/-- The quartet `01|56` is not in the R1–R4 closure of the seven specified ten-taxon profiles:
the two circular profiles `(5103)` and `(0658)`, the bridge `13|68`, and the four cherries
`12|05`, `34|05`, `67|05`, `89|05`. No premise about a network is used by this nonderivability test.
Sources: Derived here using Frohn et al., doi:10.1007/s00026-026-00830-0, Defs. 3.4 and 3.6. -/
theorem bridge_quartet_not_derivable :
    ¬ Derivable (↑seeds : Set (ProfileData (Fin 10))) (treeProfile 0 1 5 6) := by
  intro h
  have hsep : ∀ i j, i ≠ j → (regions i ∩ regions j).card ≤ 2 := by decide
  have hseed : ∀ p ∈ seeds, ∃ i, Within p (regions i) := by decide
  have hout : ¬ ∃ i, Within (treeProfile 0 1 5 6) (regions i) := by decide
  exact hout (h.within_region regions hsep hseed)

end DomainsTest.Biology.Phylogenetics.QuartetInference
