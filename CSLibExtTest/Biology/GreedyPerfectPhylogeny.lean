/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Biology.GreedyPerfectPhylogeny
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! # Tests for greedy reconstruction of zero-root perfect phylogenies

A three-cell, two-character instance with rows `[0,0]`, `[1,0]`, `[1,2]`:
the phylogeny witness, an explicit greedy run splitting by `(0, 1)` then
`(1, 2)`, and the most-frequent-mutation edge corollary.

Source: M. G. Jones et al., "Inference of single-cell phylogenies from lineage tracing data
using Cassiopeia", Genome Biology 21 (2020), 92, Methods, Definition 1, Lemma 1 and Theorem 1,
https://doi.org/10.1186/s13059-020-02000-8.
-/

namespace CSLibExtTest.Biology.GreedyPerfectPhylogeny

open WantedExt.Biology.GreedyPerfectPhylogenyWanted
open Cslib.Bioinformatics.Phylogenetics.Splits

set_option autoImplicit false

/-- Three cells, two characters: rows `[0,0]`, `[1,0]`, `[1,2]`. -/
private def M (c : Fin 3) (i : Fin 2) : Fin 3 :=
  match c.val, i.val with
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ => 0
  | _, 0 => 1
  | _, _ => 2

/-- The phylogeny clusters. -/
private def Hphy : Finset (Finset (Fin 3)) :=
  {Finset.univ, {1, 2}, {0}, {1}, {2}}

/-- The phylogeny states. -/
private def σphy (D : Finset (Fin 3)) (i : Fin 2) : Fin 3 :=
  if i = 0 then (if (1 ∈ D ∨ 2 ∈ D) ∧ 0 ∉ D then 1 else 0)
  else if 2 ∈ D ∧ 1 ∉ D ∧ 0 ∉ D then 2 else 0

/-- The instance admits a zero-root perfect phylogeny. -/
private theorem has_phy : ∃ H, IsZeroRootPerfectPhylogeny M 0 H := by
  refine ⟨Hphy, ?_, σphy, ?_, ?_, ?_, ?_⟩
  · unfold IsHierarchy
    decide
  · decide
  · decide
  · decide
  · intro q hq P D P' D' hedge hσP hσD hedge' hσP' hσD'
    unfold IsEdge at hedge hedge'
    obtain ⟨hPH, hDH, hDPss, himm⟩ := hedge
    obtain ⟨hP'H, hD'H, hD'P'ss, himm'⟩ := hedge'
    simp only [Hphy, Finset.forall_mem_insert] at himm himm'
    simp only [Finset.mem_singleton, forall_eq] at himm himm'
    obtain ⟨_, c2, _, _, _⟩ := himm
    obtain ⟨_, d2, _, _, _⟩ := himm'
    simp only [Hphy, Finset.mem_insert, Finset.mem_singleton] at hPH hDH hP'H hD'H
    have hq6 : q = (0, 0) ∨ q = (0, 1) ∨ q = (0, 2) ∨ q = (1, 0) ∨ q = (1, 1) ∨ q = (1, 2) := by
      have huniv : (Finset.univ : Finset (Fin 2 × Fin 3)) =
          {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)} := by decide
      have hmem := Finset.mem_univ q
      rw [huniv] at hmem
      simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases hq6 with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hPH with rfl|rfl|rfl|rfl|rfl <;> rcases hDH with rfl|rfl|rfl|rfl|rfl <;>
      rcases hP'H with rfl|rfl|rfl|rfl|rfl <;> rcases hD'H with rfl|rfl|rfl|rfl|rfl <;>
      first
      | exact ⟨by decide, by decide⟩
      | exact absurd hDPss (by decide)
      | exact absurd hD'P'ss (by decide)
      | exact absurd hq (by decide)
      | exact absurd hσP (by decide)
      | exact absurd hσD (by decide)
      | exact absurd hσP' (by decide)
      | exact absurd hσD' (by decide)
      | exact absurd (c2 (by decide)) (by decide)
      | exact absurd (d2 (by decide)) (by decide)

/-- An explicit greedy run: split by `(0, 1)`, then by `(1, 2)`. -/
private theorem has_run : ∃ H, GreedyRun M 0 Finset.univ H := by
  have h₁₁ : ∃ H, GreedyRun M 0 (carriers M (carriers M Finset.univ (0, 1)) (1, 2)) H :=
    ⟨_, GreedyRun.star _ (by unfold carriers; decide) (by unfold carriers; decide)⟩
  have h₁₂ : ∃ H, GreedyRun M 0
      ((carriers M Finset.univ (0, 1)) \ carriers M (carriers M Finset.univ (0, 1)) (1, 2)) H :=
    ⟨_, GreedyRun.star _ (by unfold carriers; decide) (by unfold carriers; decide)⟩
  obtain ⟨H₁₁, h₁₁⟩ := h₁₁
  obtain ⟨H₁₂, h₁₂⟩ := h₁₂
  have h₁ : GreedyRun M 0 (carriers M Finset.univ (0, 1))
      (insert (carriers M Finset.univ (0, 1)) (H₁₁ ∪ H₁₂)) :=
    GreedyRun.split _ (1, 2) H₁₁ H₁₂ (by unfold IsEligible carriers; decide)
      (by unfold IsEligible carriers; decide) h₁₁ h₁₂
  have h₂ : ∃ H, GreedyRun M 0 (Finset.univ \ carriers M Finset.univ (0, 1)) H :=
    ⟨_, GreedyRun.star _ (by unfold carriers; decide) (by unfold carriers; decide)⟩
  obtain ⟨H₂, h₂⟩ := h₂
  refine ⟨_, GreedyRun.split Finset.univ (0, 1)
    (insert (carriers M Finset.univ (0, 1)) (H₁₁ ∪ H₁₂)) H₂ ?_ ?_ h₁ h₂⟩
  · unfold IsEligible carriers
    decide
  · unfold IsEligible carriers
    decide

/-- The most frequent mutation `(0, 1)` labels an edge out of the root. -/
example : ∃ H σ D, IsHierarchy Finset.univ H ∧ ValidStates M 0 H σ ∧
    IsEdge H Finset.univ D ∧ IsMrca H (carriers M Finset.univ (0, 1)) D ∧
      σ Finset.univ (0, 1).1 = 0 ∧ σ D (0, 1).1 = (0, 1).2 := by
  have : Nonempty (Fin 3) := ⟨0⟩
  obtain ⟨_, _, hpart3⟩ := greedy_isZeroRootPerfectPhylogeny 2 M 0 has_phy
  refine hpart3 (0, 1) ?_ ?_ ?_
  · decide
  · unfold carriers
    decide
  · unfold carriers
    decide

/-- The explicit run is a hierarchy with valid states. -/
example : ∃ H σ, GreedyRun M 0 Finset.univ H ∧ IsHierarchy Finset.univ H ∧
    ValidStates M 0 H σ ∧ MrcaPlacement M 0 H σ := by
  have : Nonempty (Fin 3) := ⟨0⟩
  obtain ⟨H, hrun⟩ := has_run
  obtain ⟨_, hpart2, _⟩ := greedy_isZeroRootPerfectPhylogeny 2 M 0 has_phy
  obtain ⟨hhier, σ, hvalid, hplace⟩ := hpart2 H hrun
  exact ⟨H, σ, hrun, hhier, hvalid, hplace⟩

end CSLibExtTest.Biology.GreedyPerfectPhylogeny
