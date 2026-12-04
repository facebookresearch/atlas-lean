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
optimization on an annotation whose transform makes two rows denser, with set bits counted by
`hammingNorm`. Closed checks: `hammingNorm` counts the entries equal to `true`; Algorithm 1 halts
from every vertex and returns the original rows, so by Proposition 1 every RowDiff cycle holds an
anchor; it does not halt from every vertex once the sink or the cycle loses its anchor; the
optimized anchors make no row denser (Proposition 4). Each run throws on a disagreement.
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

/-- Algorithm 1 halts from every vertex: the anchor `2` is reached from `0`, `1` and `2`, and the
anchor `4` from `3` and `4`. -/
theorem dom_reconstruct₁ (B : Fin 5 → Fin 3 → Bool) (i : Fin 5) :
    (reconstruct succ₁ anchors₁ B i).Dom := by
  rw [dom_reconstruct_iff]
  fin_cases i
  · exact ⟨2, .head (Option.mem_def.2 rfl) (.single (Option.mem_def.2 rfl)), rfl⟩
  · exact ⟨2, .single (Option.mem_def.2 rfl), rfl⟩
  · exact ⟨2, .refl, rfl⟩
  · exact ⟨4, .single (Option.mem_def.2 rfl), rfl⟩
  · exact ⟨4, .refl, rfl⟩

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
  rintro ⟨j, hj, haj⟩
  rcases Relation.ReflTransGen.cases_head hj with rfl | ⟨w, hw, -⟩
  · exact absurd haj (by decide)
  · rw [Option.mem_def, show succ₁ 2 = none from rfl] at hw
    cases hw

/-- Rows whose transform for `anchors₁` makes the rows of `0` and `3` denser. -/
def A₂ : Fin 5 → Fin 3 → Bool :=
  ![![false, false, true], ![true, true, false], ![true, true, true], ![false, false, false],
    ![true, false, true]]

-- The Hamming norm of a row counts its entries equal to `true`: the source's popcount.
example {L : Type*} [Fintype L] (x : L → Bool) :
    hammingNorm x = (Finset.univ.filter fun l => x l = true).card := by
  unfold hammingNorm
  congr 1
  refine Finset.filter_congr fun l _ => ?_
  cases x l
  · exact ⟨fun h => absurd rfl h, fun h => absurd h Bool.false_ne_true⟩
  · exact ⟨fun _ => rfl, fun _ h => absurd h.symm Bool.false_ne_true⟩

/-- The source's anchor optimization: the anchors of `anchors₁`, and the vertices whose
transformed row has more set bits than their original row. -/
def anchors₂ : Fin 5 → Bool := fun v =>
  anchors₁ v || decide (hammingNorm (A₂ v) < hammingNorm (transform succ₁ anchors₁ A₂ v))

#guard hammingNorm (transform succ₁ anchors₁ A₂ 0) = 3
#guard hammingNorm (A₂ 0) = 1
#guard hammingNorm (transform succ₁ anchors₁ A₂ 3) = 2
#guard hammingNorm (A₂ 3) = 0
#guard (List.finRange 5).map anchors₂ = [true, false, true, true, true]
#guard (List.finRange 5).all fun v =>
  hammingNorm (transform succ₁ anchors₂ A₂ v) ≤ hammingNorm (A₂ v)

-- Proposition 4 for the optimized anchors.
example (v : Fin 5) : hammingNorm (transform succ₁ anchors₂ A₂ v) ≤ hammingNorm (A₂ v) :=
  hammingNorm_transform_le succ₁ anchors₁ anchors₂ A₂ (by decide) (by decide) v

end Cslib.Bioinformatics.Assembly.RowDiff
