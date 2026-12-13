/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image

/-! # Temporal projection and union need not preserve coalescing -/

@[expose] public section

namespace Cslib.Databases.TemporalCoalescing

/-- A payload with a nonempty half-open interval of natural-number times. -/
abbrev Row (α : Type*) := α × {p : ℕ × ℕ // p.1 < p.2}

/-- Distinct rows of equal payload have neither overlapping nor adjacent intervals. -/
def Coalesced {α : Type*} (r : Finset (Row α)) : Prop :=
  ∀ x ∈ r, ∀ y ∈ r, x ≠ y → x.1 = y.1 →
    x.2.val.2 < y.2.val.1 ∨ y.2.val.2 < x.2.val.1

/-- Apply a projection to each payload, preserving the interval and discarding duplicate rows. -/
def project {α β : Type*} [DecidableEq β] (f : α → β) (r : Finset (Row α)) :
    Finset (Row β) :=
  r.image fun x => (f x.1, x.2)

private def early : {p : ℕ × ℕ // p.1 < p.2} := ⟨(0, 1), by decide⟩
private def late : {p : ℕ × ℕ // p.1 < p.2} := ⟨(1, 2), by decide⟩

/-- There are coalesced finite sets of rows, with nonempty half-open intervals over `ℕ`, whose
projection onto the first payload component is not coalesced, and there are two coalesced such
sets whose union is not coalesced. Compare Böhlen, Snodgrass and Soo, *Coalescing in Temporal
Databases*, Theorem 4.1, p. 183; the statement in this finite half-open model is derived here. -/
theorem project_and_union_can_destroy_coalescing :
    (∃ r : Finset (Row (Bool × Bool)), Coalesced r ∧ ¬ Coalesced (project Prod.fst r)) ∧
      ∃ r s : Finset (Row Bool), Coalesced r ∧ Coalesced s ∧ ¬ Coalesced (r ∪ s) := by
  constructor
  · refine ⟨{((false, false), early), ((false, true), late)}, ?_, ?_⟩
    · unfold Coalesced
      decide
    · unfold Coalesced project
      decide
  · refine ⟨{(false, early)}, {(false, late)}, ?_, ?_, ?_⟩
    · unfold Coalesced
      decide
    · unfold Coalesced
      decide
    · unfold Coalesced
      decide

end Cslib.Databases.TemporalCoalescing
