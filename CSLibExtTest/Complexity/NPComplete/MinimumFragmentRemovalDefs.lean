/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumFragmentRemovalDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MinimumErrorCorrection (MinimumErrorCorrectionInstance)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumErrorCorrectionInstance) :
    minimumFragmentRemovalDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumFragmentRemovalFeasible i := by
  simp [minimumFragmentRemovalDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MinimumErrorCorrectionInstance

/-- A graph on at most two vertices is bipartite: give each vertex its own index as color. -/
private theorem bipartite_two {V : Type*} (G : SimpleGraph V) (f : V → Fin 2)
    (hf : Function.Injective f) : G.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk f fun h => fun e => h.ne (hf e)⟩

/-- One column, the rows `0` and `1`, no removal allowed. -/
private abbrev yes : MinimumErrorCorrectionInstance := (1, [[0], [1]], 0)

/-- Two columns, the rows `00`, `10` and `01`: each two of them conflict. -/
private abbrev tri (K : ℕ) : MinimumErrorCorrectionInstance := (2, [[0, 0], [1, 0], [0, 1]], K)

/-- Rows conflict where one has `0` and the other `1`; a hole `2` conflicts with nothing. -/
example : ConflictAt [0] [1] 0 ∧ ¬ ConflictAt [2] [1] 0 ∧ ¬ ConflictAt [] [1] 0 := by
  unfold ConflictAt; decide

/-- Keeping both fragments of `yes` leaves a graph on two vertices. -/
private theorem yes_feasible : MinimumFragmentRemovalFeasible yes :=
  ⟨∅, by decide, bipartite_two _ (fun v => v.1) fun a b h => Subtype.ext h⟩

/-- The decision problem accepts `yes`. -/
example : minimumFragmentRemovalDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed MinimumErrorCorrection.WellFormed; decide, yes_feasible⟩

/-- The three fragments of `tri` pairwise conflict at some column. -/
private theorem tri_conflicts : ∀ a b : Fin 3, a ≠ b →
    ∃ k : Fin 2, ConflictAt ([[0, 0], [1, 0], [0, 1]].get a) ([[0, 0], [1, 0], [0, 1]].get b) k :=
      by
  unfold ConflictAt
  decide

/-- The three fragments of `tri` form a triangle in the conflict graph. -/
private theorem tri_adj (K : ℕ) (a b : Fin 3) (h : a ≠ b) :
    (fragmentConflictGraph (tri K)).Adj a b := by
  rw [fragmentConflictGraph, SimpleGraph.fromRel_adj]
  exact ⟨h, Or.inl (tri_conflicts a b h)⟩

/-- With no fragment removed the triangle remains, and a triangle has no two-coloring. -/
private theorem tri_infeasible : ¬ MinimumFragmentRemovalFeasible (tri 0) := by
  rintro ⟨R, hR, ⟨c⟩⟩
  have hR0 : R = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hR)
  subst hR0
  have m : ∀ a : Fin 3, a ∈ ((↑(∅ : Finset (Fin 3)) : Set (Fin 3))ᶜ) := by simp
  have hv : ∀ a b : Fin 3, a ≠ b → c ⟨a, m a⟩ ≠ c ⟨b, m b⟩ :=
    fun a b h => c.valid (tri_adj 0 a b h)
  have key : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x ≠ z → False := by decide
  exact key _ _ _ (hv 0 1 (by decide)) (hv 1 2 (by decide)) (hv 0 2 (by decide))

/-- It rejects the well-formed triangle with bound `0`. -/
example : WellFormed (tri 0) ∧ minimumFragmentRemovalDec (bitEncode (tri 0)) = false :=
  ⟨by unfold WellFormed MinimumErrorCorrection.WellFormed; decide,
    by simp [minimumFragmentRemovalDec, bitDecode_bitEncode, tri_infeasible]⟩

/-- Removing fragment `0` leaves two fragments, so with bound `1` the triangle is accepted. -/
example : minimumFragmentRemovalDec (bitEncode (tri 1)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed MinimumErrorCorrection.WellFormed; decide,
    {0}, by decide, bipartite_two _ (fun v => ⟨v.1.1 - 1, by
      have := v.1.2
      change v.1.1 < 3 at this
      omega⟩) fun a b h => ?_⟩
  have ha := a.2
  have hb := b.2
  simp only [Set.mem_compl_iff, Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
  have ha' : a.1.1 ≠ 0 := fun e => ha (Fin.ext e)
  have hb' : b.1.1 ≠ 0 := fun e => hb (Fin.ext e)
  have h' := congrArg Fin.val h
  simp only at h'
  exact Subtype.ext (Fin.ext (by omega))

/-- An entry `3` is malformed, as in MINIMUM ERROR CORRECTION. -/
example : ¬ WellFormed ((1, [[3]], 0) : Inst) := by
  unfold WellFormed MinimumErrorCorrection.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumFragmentRemovalDec [true] = false := by
  have h : bitDecode (α := MinimumErrorCorrectionInstance) [true] = none := rfl
  simp [minimumFragmentRemovalDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval
