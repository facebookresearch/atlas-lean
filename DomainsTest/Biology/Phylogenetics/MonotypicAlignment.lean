/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MonotypicAlignment

/-! # Tests for monotypic alignment optimality

Concrete checks of `monotypic_ml_optimal`: a gapped one-site alignment and a
gap-free two-site alignment on two taxa, evaluated on two rooted binary
topologies, and a gapped one-site alignment on three taxa comparing two
different topologies.
-/

namespace DomainsTest.Biology.MonotypicAlignment

open WantedExt.Biology.MonotypicAlignmentWanted

/-- One site: taxon `0` shows nucleotide `0`, taxon `1` is gapped. -/
private def A : Fin 1 → Fin 2 → Option (Fin 4) := fun _ s => if s = 0 then some 0 else none

/-- Two gap-free sites, both showing nucleotide `2`. -/
private def A2 : Fin 2 → Fin 2 → Option (Fin 4) := fun _ _ => some 2

/-- A two-taxon tree. -/
private def T : Topology (Fin 2) := .node (.leaf 0) (.leaf 1)

/-- The same tree with leaves swapped. -/
private def U : Topology (Fin 2) := .node (.leaf 1) (.leaf 0)

/-- The two taxa, as a finset. -/
private theorem huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  ext x
  fin_cases x <;> simp

/-- The two-taxon tree is well formed. -/
private theorem hT : WellFormed T := by
  simp [WellFormed, T, leafLabels, huniv2]

/-- The swapped tree is well formed. -/
private theorem hU : WellFormed U := by
  have hT' := hT
  simp only [WellFormed, T, leafLabels] at hT'
  simp only [WellFormed, U, leafLabels]
  rw [add_comm]
  exact hT'

/-- The gapped one-site alignment is monotypic. -/
private theorem hA : Monotypic A := by
  intro i
  refine ⟨0, ⟨0, by simp [A]⟩, fun s => ?_⟩
  by_cases hs : s = 0 <;> simp [A, hs]

/-- The two-site gap-free alignment is monotypic. -/
private theorem hA2 : Monotypic A2 := by
  intro i
  exact ⟨2, ⟨0, rfl⟩, fun s => Or.inr rfl⟩

/-- The optimized likelihood of the gapped one-site alignment is `1/4`. -/
theorem test_ml_value : mlLikelihood A T = 1 / 4 := by
  have h := (monotypic_ml_optimal (Fin 2) 1 A hA T hT).1
  simpa using h

/-- The swapped two-taxon tree is no better on the gapped alignment. -/
theorem test_ml_opt : mlLikelihood A U ≤ mlLikelihood A T :=
  (monotypic_ml_optimal (Fin 2) 1 A hA T hT).2 U hU

/-- The optimized likelihood of the two-site gap-free alignment is `(1/4)^2`. -/
theorem test_ml_value_two : mlLikelihood A2 T = (1 / 4 : ℝ) ^ 2 :=
  (monotypic_ml_optimal (Fin 2) 2 A2 hA2 T hT).1

/-- The two-site gap-free alignment has the same optimized likelihood on the swapped tree. -/
theorem test_ml_value_two_swapped : mlLikelihood A2 U = (1 / 4 : ℝ) ^ 2 :=
  (monotypic_ml_optimal (Fin 2) 2 A2 hA2 U hU).1

/-- The swapped two-taxon tree is no better on the two-site gap-free alignment. -/
theorem test_ml_opt_two : mlLikelihood A2 U ≤ mlLikelihood A2 T :=
  (monotypic_ml_optimal (Fin 2) 2 A2 hA2 T hT).2 U hU

/-- The two well-formed trees share the same optimized likelihood here. -/
theorem test_ml_equal : mlLikelihood A T = mlLikelihood A U := by
  have h1 := (monotypic_ml_optimal (Fin 2) 1 A hA T hT).1
  have h2 := (monotypic_ml_optimal (Fin 2) 1 A hA U hU).1
  rw [h1, h2]

/-- One site on three taxa: taxa `0` and `1` show nucleotide `1`, taxon `2` is gapped. -/
private def A3 : Fin 1 → Fin 3 → Option (Fin 4) :=
  fun _ s => if s = 2 then none else some 1

/-- The three-taxon tree `((0, 1), 2)`. -/
private def T3 : Topology (Fin 3) := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)

/-- The three-taxon tree `((0, 2), 1)`, a different topology. -/
private def U3 : Topology (Fin 3) := .node (.node (.leaf 0) (.leaf 2)) (.leaf 1)

/-- The three taxa, as a finset. -/
private theorem huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
  ext x
  fin_cases x <;> simp

/-- The `((0, 1), 2)` tree is well formed. -/
private theorem hT3 : WellFormed T3 := by
  simp [WellFormed, T3, leafLabels, huniv3]

/-- The `((0, 2), 1)` tree is well formed. -/
private theorem hU3 : WellFormed U3 := by
  have hT3' := hT3
  simp only [WellFormed, T3, leafLabels] at hT3'
  simp only [WellFormed, U3, leafLabels]
  rw [add_assoc, add_comm ({2} : Multiset (Fin 3)) {1}, ← add_assoc]
  exact hT3'

/-- The gapped three-taxon alignment is monotypic. -/
private theorem hA3 : Monotypic A3 := by
  intro i
  refine ⟨1, ⟨0, by simp [A3, show (0 : Fin 3) ≠ 2 by decide]⟩, fun s => ?_⟩
  by_cases hs : s = 2 <;> simp [A3, hs]

/-- The optimized likelihood of the gapped three-taxon alignment is `1/4`. -/
theorem test_ml_value_three : mlLikelihood A3 T3 = 1 / 4 := by
  have h := (monotypic_ml_optimal (Fin 3) 1 A3 hA3 T3 hT3).1
  simpa using h

/-- The other three-taxon topology is no better on the gapped alignment. -/
theorem test_ml_opt_three : mlLikelihood A3 U3 ≤ mlLikelihood A3 T3 :=
  (monotypic_ml_optimal (Fin 3) 1 A3 hA3 T3 hT3).2 U3 hU3

end DomainsTest.Biology.MonotypicAlignment
