/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumSnpRemovalDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MinimumFragmentRemoval (fragmentConflictGraph)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumErrorCorrectionInstance) :
    minimumSnpRemovalDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumSnpRemovalFeasible i := by
  simp [minimumSnpRemovalDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MinimumErrorCorrectionInstance

open MinimumFragmentRemoval (ConflictAt)

/-- Well-formedness is that of MINIMUM ERROR CORRECTION. -/
private theorem wf_iff (i : Inst) :
    WellFormed i ↔ ∀ r ∈ i.2.1, r.length = i.1 ∧ ∀ x ∈ r, x ≤ 2 := Iff.rfl

/-- A graph on at most two vertices is bipartite: give each vertex its own index as color. -/
private theorem bipartite_two {V : Type*} (G : SimpleGraph V) (f : V → Fin 2)
    (hf : Function.Injective f) : G.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk f fun h => fun e => h.ne (hf e)⟩

/-- Removing a column turns its entries into holes. -/
example : removeColumns ((2, [[0, 1]], 0) : Inst) {0} = (2, [[2, 1]], 0) := by decide

/-- One column, the rows `0` and `1`, no column removed. -/
private abbrev yes : MinimumErrorCorrectionInstance := (1, [[0], [1]], 0)

/-- Two columns, the rows `00`, `10` and `01`. -/
private abbrev tri (K : ℕ) : MinimumErrorCorrectionInstance := (2, [[0, 0], [1, 0], [0, 1]], K)

/-- Two fragments never need a removal. -/
private theorem yes_feasible : MinimumSnpRemovalFeasible yes :=
  ⟨∅, by decide, bipartite_two _ (fun v => v) fun _ _ h => h⟩

/-- The decision problem accepts `yes`. -/
example : minimumSnpRemovalDec (bitEncode yes) = true := (dec_bitEncode _).2
  ⟨by rw [wf_iff]; decide,
    yes_feasible⟩

/-- With no column removed the three fragments pairwise conflict. -/
private theorem tri_conflicts : ∀ a b : Fin 3, a ≠ b →
    ∃ k : Fin 2, ConflictAt (((removeColumns (tri 0) ∅).2.1).get a)
      (((removeColumns (tri 0) ∅).2.1).get b) k := by
  unfold ConflictAt
  decide

/-- Removing no column leaves a triangle in the conflict graph, which has no two-coloring. -/
private theorem tri_infeasible : ¬ MinimumSnpRemovalFeasible (tri 0) := by
  rintro ⟨C, hC, ⟨c⟩⟩
  have hC0 : C = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hC)
  subst hC0
  have hv : ∀ a b : Fin 3, a ≠ b → c a ≠ c b := fun a b h =>
    c.valid ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h, Or.inl (tri_conflicts a b h)⟩)
  have key : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x ≠ z → False := by decide
  exact key _ _ _ (hv 0 1 (by decide)) (hv 1 2 (by decide)) (hv 0 2 (by decide))

/-- It rejects the well-formed triangle with bound `0`. -/
example : WellFormed (tri 0) ∧ minimumSnpRemovalDec (bitEncode (tri 0)) = false :=
  ⟨by rw [wf_iff]; decide,
    by simp [minimumSnpRemovalDec, bitDecode_bitEncode, tri_infeasible]⟩

/-- Removing both columns leaves only holes, which conflict with nothing: with bound `2` the
triangle is accepted. -/
example : minimumSnpRemovalDec (bitEncode (tri 2)) = true := by
  have hno : ∀ a b : Fin 3, ¬ ∃ k : Fin 2,
      ConflictAt (((removeColumns (tri 2) Finset.univ).2.1).get a)
        (((removeColumns (tri 2) Finset.univ).2.1).get b) k := by
    unfold ConflictAt
    decide
  refine (dec_bitEncode _).2
    ⟨by rw [wf_iff]; decide,
      Finset.univ, by decide, ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {a b} h => ?_⟩⟩
  rw [MinimumFragmentRemoval.fragmentConflictGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h' | h'
  · exact absurd h' (hno a b)
  · exact absurd h' (hno b a)

/-- An entry `3` is malformed, as in MINIMUM FRAGMENT REMOVAL. -/
example : ¬ WellFormed ((1, [[3]], 0) : Inst) := by
  unfold WellFormed MinimumFragmentRemoval.WellFormed MinimumErrorCorrection.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumSnpRemovalDec [true] = false := by
  have h : bitDecode (α := MinimumErrorCorrectionInstance) [true] = none := rfl
  simp [minimumSnpRemovalDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval
