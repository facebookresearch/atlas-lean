/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.RowDiff
public meta import CSLibExt.Bioinformatics.Assembly.RowDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# RowDiff tests

Executed fixtures: on five vertices with the successor path `0 → 1 → 2` (a sink) and the RowDiff
cycle `3 → 4 → 3`, the transformed rows of a three-label annotation, and the source's anchor
optimization on an annotation whose transform makes two rows denser. Closed checks: Algorithm 1
halts from every vertex and returns the original rows, so by Proposition 1 every RowDiff cycle
holds an anchor; it does not halt from every vertex once the sink or the cycle loses its anchor;
the optimized anchors make no row denser (Proposition 4). Each run throws on a disagreement.
-/

namespace Cslib.Bioinformatics.Assembly.RowDiff

/-- The successor choice: `0 → 1 → 2`, a sink at `2`, and the cycle `3 → 4 → 3`. -/
def succ₁ : Fin 5 → Option (Fin 5) := ![some 1, some 2, none, some 4, some 3]

/-- Anchors at the sink `2` and at `4` on the cycle. -/
def anchors₁ : Fin 5 → Bool := ![false, false, true, false, true]

/-- Rows over three labels. -/
def A₁ : Fin 5 → Fin 3 → Bool :=
  ![![true, true, false], ![true, true, true], ![false, true, true], ![true, false, false],
    ![true, false, true]]

-- A non-anchor's row is XOR-ed with its successor's row; anchors keep theirs.
#guard transform succ₁ anchors₁ A₁ 0 = ![false, false, true]
#guard transform succ₁ anchors₁ A₁ 1 = ![true, false, false]
#guard transform succ₁ anchors₁ A₁ 2 = A₁ 2
#guard transform succ₁ anchors₁ A₁ 3 = ![false, false, true]
#guard transform succ₁ anchors₁ A₁ 4 = A₁ 4

-- A sink that is not an anchor keeps its row.
#guard transform succ₁ (fun _ => false) A₁ 2 = A₁ 2

-- The successor iterates from `0` reach the sink `2` and then stop.
#guard succIter succ₁ 2 0 = some 2
#guard succIter succ₁ 3 0 = none
#guard succIter succ₁ 5 3 = some 4

/-- Algorithm 1 halts from every vertex: the anchor `2` is reached from `0`, `1` and `2`, and the
anchor `4` from `3` and `4`. -/
theorem dom_reconstruct₁ (B : Fin 5 → Fin 3 → Bool) (i : Fin 5) :
    (reconstruct succ₁ anchors₁ B i).Dom := by
  rw [dom_reconstruct_iff]
  fin_cases i
  · exact ⟨2, 2, rfl, rfl⟩
  · exact ⟨1, 2, rfl, rfl⟩
  · exact ⟨0, 2, rfl, rfl⟩
  · exact ⟨1, 4, rfl, rfl⟩
  · exact ⟨0, 4, rfl, rfl⟩

-- Proposition 1, "only if": every RowDiff cycle of `succ₁` holds an anchor of `anchors₁`.
example : ∀ (r : ℕ) (c : Fin r → Fin 5), IsCycle succ₁ c → ∃ j, anchors₁ (c j) = true :=
  ((forall_dom_reconstruct_iff succ₁ anchors₁ A₁).1 (dom_reconstruct₁ A₁)).2

-- Propositions 1 and 2: Algorithm 1 on the transformed matrix returns every original row.
example (i : Fin 5) :
    reconstruct succ₁ anchors₁ (transform succ₁ anchors₁ A₁) i = Part.some (A₁ i) := by
  have h := dom_reconstruct₁ (transform succ₁ anchors₁ A₁) i
  rw [Part.eq_some_iff, ← eq_of_mem_reconstruct succ₁ anchors₁ A₁ (Part.get_mem h)]
  exact Part.get_mem h

-- The cycle `3 → 4 → 3`, listed from `3`.
example : IsCycle succ₁ ![(3 : Fin 5), 4] :=
  ⟨by decide, by decide, by decide⟩

-- Proposition 1, "only if": without the anchor at the sink, Algorithm 1 does not halt everywhere.
example (B : Fin 5 → Fin 3 → Bool) :
    ¬ ∀ i, (reconstruct succ₁ ![false, false, false, false, true] B i).Dom := fun h =>
  absurd (((forall_dom_reconstruct_iff succ₁ _ B).1 h).1 2 rfl) (by decide)

-- Proposition 1, "only if": without an anchor on the cycle, Algorithm 1 does not halt everywhere.
example (B : Fin 5 → Fin 3 → Bool) :
    ¬ ∀ i, (reconstruct succ₁ ![false, false, true, false, false] B i).Dom := fun h => by
  obtain ⟨j, hj⟩ := ((forall_dom_reconstruct_iff succ₁ _ B).1 h).2 2 ![3, 4]
    ⟨by decide, by decide, by decide⟩
  revert hj
  fin_cases j <;> decide

-- At a sink that is not an anchor, Algorithm 1 does not halt.
example (B : Fin 5 → Fin 3 → Bool) :
    ¬ (reconstruct succ₁ ![false, false, false, false, true] B 2).Dom := by
  rw [dom_reconstruct_iff]
  rintro ⟨n, j, hn, hj⟩
  cases n with
  | zero =>
    cases hn
    exact absurd hj (by decide)
  | succ n => exact absurd hn (by simp [succIter, succ₁])

/-- Rows whose transform for `anchors₁` makes the rows of `0` and `3` denser. -/
def A₂ : Fin 5 → Fin 3 → Bool :=
  ![![false, false, true], ![true, true, false], ![true, true, true], ![false, false, false],
    ![true, false, true]]

/-- The source's anchor optimization: the anchors of `anchors₁`, and the vertices whose
transformed row has more set bits than their original row. -/
def anchors₂ : Fin 5 → Bool := fun v =>
  anchors₁ v || decide (popcount (A₂ v) < popcount (transform succ₁ anchors₁ A₂ v))

#guard popcount (transform succ₁ anchors₁ A₂ 0) = 3
#guard popcount (A₂ 0) = 1
#guard popcount (transform succ₁ anchors₁ A₂ 3) = 2
#guard popcount (A₂ 3) = 0
#guard (List.finRange 5).map anchors₂ = [true, false, true, true, true]
#guard (List.finRange 5).all fun v => popcount (transform succ₁ anchors₂ A₂ v) ≤ popcount (A₂ v)

-- Proposition 4 for the optimized anchors.
example (v : Fin 5) : popcount (transform succ₁ anchors₂ A₂ v) ≤ popcount (A₂ v) :=
  popcount_transform_le succ₁ anchors₁ anchors₂ A₂ (by decide) (by decide) v

end Cslib.Bioinformatics.Assembly.RowDiff
