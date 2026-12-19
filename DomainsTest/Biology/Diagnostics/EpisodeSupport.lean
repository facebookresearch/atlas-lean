/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Diagnostics.EpisodeSupport
import Mathlib.Tactic.NormNum

/-! Focused examples for direct annotations, descendant inheritance, empty support, and monotonicity. -/

open Set
open Domains.Biology.Diagnostics.EpisodeSupport

namespace DomainsTest.Biology.Diagnostics.EpisodeSupport

private def window : ObservationWindow (Fin 2) (Fin 3) where
  eligible := Set.univ
  concepts := Set.univ
  eligible_finite := Set.finite_univ
  concepts_finite := Set.finite_univ
  hierarchy := {p | p.1.1 < p.2.1}
  hierarchy_acyclic := by
    intro c hcycle
    have hlt {a b : (Set.univ : Set (Fin 3))}
        (h : Relation.TransGen (fun x y ↦ x.1 < y.1) a b) : a.1 < b.1 := by
      induction h using Relation.TransGen.trans_induction_on with
      | single h => exact h
      | trans _ _ ih₁ ih₂ => exact lt_trans ih₁ ih₂
    exact (lt_irrefl _ (hlt hcycle))

private def episode (i : Fin 2) : window.eligible := ⟨i, Set.mem_univ _⟩
private def concept (i : Fin 3) : window.concepts := ⟨i, Set.mem_univ _⟩

private def annotations : SetRel window.eligible window.concepts :=
  {p | (p.1.1 = 0 ∧ (p.2.1 = 0 ∨ p.2.1 = 1)) ∨ (p.1.1 = 1 ∧ p.2.1 = 2)}

private def directOnly : SetRel window.eligible window.concepts :=
  {p | p.1 = episode 0 ∧ p.2 = concept 0}

/-- A direct annotation counts for the concept itself. -/
example : episode 0 ∈ episodeSupport window annotations (concept 0) :=
  annotation_mem_episodeSupport window annotations (by simp [annotations, episode, concept])

/-- An annotation to a strict descendant counts for the ancestor. -/
example : episode 1 ∈ episodeSupport window annotations (concept 0) := by
  refine ⟨concept 2, ?_, Relation.ReflTransGen.single ?_⟩
  · simp [annotations, episode, concept]
  · change (0 : ℕ) < 2
    norm_num

/-- No direct annotations give the empty support and count zero. -/
example : episodeSupport window ∅ (concept 0) = ∅ ∧ reportedCount window ∅ (concept 0) = 0 := by
  simp [episodeSupport, reportedCount]

/-- The report's second component is exactly the cardinality of its support. -/
example : (report window directOnly (concept 0)).2 =
    (episodeSupport window directOnly (concept 0)).ncard :=
  report_snd window directOnly (concept 0)

/-- Removing all but one direct annotation cannot increase the root count. -/
example : reportedCount window directOnly (concept 0) ≤
    reportedCount window annotations (concept 0) := by
  apply reportedCount_mono_annotations window
  rintro ⟨e, c⟩ h
  change e = episode 0 ∧ c = concept 0 at h
  rcases h with ⟨rfl, rfl⟩
  simp [annotations, episode, concept]

end DomainsTest.Biology.Diagnostics.EpisodeSupport
