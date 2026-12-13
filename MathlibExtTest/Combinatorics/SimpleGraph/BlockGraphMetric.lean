/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BlockGraphMetric

namespace BlockGraphMetricTest
open SimpleGraph SimpleGraph.BlockMetric

-- Two triangles 012 and 034 sharing just the vertex 0. Their cycles do not preclude zero
-- hyperbolicity on vertices. Distances through the shared vertex require two incidence edges
-- per original step, not one edge per step.
private def bowtie : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0 ∨ (x.val ≤ 2 ↔ y.val ≤ 2))
  symm := ⟨by intro x y h; exact ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance : DecidableRel bowtie.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ≠ _ ∧ (_ = _ ∨ _ = _ ∨ (_ ≤ _ ↔ _ ≤ _))))
private theorem bowConn : bowtie.Connected := by decide +kernel
example : check bowtie = true := by decide +kernel
private theorem bowBlocks : CliqueBlocks bowtie := (check_iff _ bowConn).mp (by decide +kernel)
example : (incidence bowtie).IsTree := incidence_isTree bowConn bowBlocks
example : (incidence bowtie).dist (.inl 1) (.inl 4) = 4 := by
  rw [incidence_dist bowConn, ← distance_eq]; decide +kernel

-- In the diamond K₄ minus 01 the pairs (01,23), (02,13), (03,12) give sums 3,2,2.
private def diamond : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ (2 ≤ x.val ∨ 2 ≤ y.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance : DecidableRel diamond.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ≤ _ ∨ _ ≤ _)))
example : distance diamond 0 1 + distance diamond 2 3 = 3 ∧
    distance diamond 0 2 + distance diamond 1 3 = 2 ∧
    distance diamond 0 3 + distance diamond 1 2 = 2 := by decide +kernel
example : ¬ CliqueBlocks diamond := by rw [← check_iff _ (by decide +kernel)]; decide +kernel

-- The four-cycle's diagonals give sums 4,2,2. At order one there is no obstruction.
private def cycle : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun i j => j = i + 1)
private instance : DecidableRel cycle.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))
example : check cycle = false ∧ distance cycle 0 2 + distance cycle 1 3 = 4 := by decide +kernel
example : check (⊥ : SimpleGraph (Fin 1)) = true := by decide +kernel

-- The clique-block premise in the deletion test matters: in the diamond, 0 and 1 are
-- nonadjacent neighbors of 2, and remain connected via 3 after deleting 2.
example : diamond.Adj 2 0 ∧ diamond.Adj 2 1 ∧ ¬diamond.Adj 0 1 ∧
    (diamond.induce {x : Fin 4 | x ≠ 2}).Reachable ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  let H := diamond.induce {x : Fin 4 | x ≠ 2}
  have a : H.Adj ⟨0, by decide⟩ ⟨3, by decide⟩ := by decide
  have b : H.Adj ⟨3, by decide⟩ ⟨1, by decide⟩ := by decide
  exact a.reachable.trans b.reachable

end BlockGraphMetricTest
