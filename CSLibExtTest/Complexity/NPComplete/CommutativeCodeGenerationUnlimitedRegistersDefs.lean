/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersDefs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open CodeGenerationWithUnlimitedRegisters (Graph IsLeaf Instruction Registers Step)

/-- The expression `v₂ = v₀ op v₁`: arcs `2 → 0` in `L` and `2 → 1` in `R`, bound `K`. -/
private abbrev tri (K : ℕ) : CommutativeCodeGenerationUnlimitedRegistersInstance :=
  (3, [(2, 0, true), (2, 1, false)], K)

/-- A vertex `1` with a left operand `0` and no right operand, bound `5`. -/
private abbrev oneArc : CommutativeCodeGenerationUnlimitedRegistersInstance := (2, [(1, 0, true)], 5)

example (i : CommutativeCodeGenerationUnlimitedRegistersInstance) :
    commutativeCodeGenerationUnlimitedRegistersDec (bitEncode i) = true ↔
      WellFormed i ∧ CommutativeCodeGenerationUnlimitedRegistersFeasible i := by
  simp [commutativeCodeGenerationUnlimitedRegistersDec, bitDecode_bitEncode]

/-- Every arc of `tri` leaves vertex `2` and enters `0` or `1`. -/
private theorem tri_adj (K : ℕ) (v u : Fin 3) (h : (Graph (tri K)).Adj v u) :
    (v : ℕ) = 2 ∧ (u : ℕ) ≠ 2 := by
  obtain ⟨b, hb⟩ := h
  have key : ∀ v u : Fin 3, ∀ b : Bool,
      ((v : ℕ), (u : ℕ), b) ∈ [((2 : ℕ), (0 : ℕ), true), (2, 1, false)] →
        (v : ℕ) = 2 ∧ (u : ℕ) ≠ 2 := by decide
  exact key v u b hb

/-- `0` and `1` are the leaves of `tri`. -/
private theorem tri_leaf (K : ℕ) (u : Fin 3) (hu : (u : ℕ) ≠ 2) : IsLeaf (tri K) u :=
  fun w h => hu (tri_adj K u w h).1

private theorem tri_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (tri K) := by
  unfold WellFormed
  refine ⟨by dsimp only; decide, by dsimp only; decide, fun v h => ?_, fun v => ?_,
    by dsimp only; decide, hK⟩
  · have key : ∀ a b, Relation.TransGen (Graph (tri K)).Adj a b →
        (a : ℕ) = 2 ∧ (b : ℕ) ≠ 2 := by
      intro a b h
      induction h with
      | single h => exact tri_adj K _ _ h
      | tail _ h ih => exact absurd (tri_adj K _ _ h).1 ih.2
    exact (key v v h).2 (key v v h).1
  · refine (Set.ncard_le_ncard (t := ({0, 1} : Set (Fin 3))) (fun u hu => ?_)).trans
      (Set.ncard_pair (by decide)).le
    have := (tri_adj K v u hu).2
    fin_cases u <;> simp_all

/-- One instruction `r₀ ← r₀ op r₁` computes the root. -/
private theorem tri_feasible : CommutativeCodeGenerationUnlimitedRegistersFeasible (tri 1) := by
  let s₀ : Registers 3 := fun r => if r = 0 then some 0 else if r = 1 then some 1 else none
  have hs₀ : ∀ r u, s₀ r = some u → (r = 0 ∧ (u : ℕ) = 0) ∨ (r = 1 ∧ (u : ℕ) = 1) := by
    intro r u h
    simp only [s₀] at h
    split_ifs at h <;> cases h <;> simp_all
  refine ⟨[CommInstruction.base (Instruction.op 0 1)], le_rfl,
    fun k => if (k : ℕ) = 0 then s₀ else Function.update s₀ 0 (some 2), ?_, ?_, ?_, ?_⟩
  · intro r u h
    apply tri_leaf
    have := hs₀ r u h
    omega
  · intro u hu
    have hu2 : (u : ℕ) ≠ 2 := fun h2 => hu 0 ⟨true, by simp [h2]⟩
    fin_cases u
    · exact ⟨0, rfl, fun r hr => by have := hs₀ r _ hr; simp at this; omega⟩
    · exact ⟨1, rfl, fun r hr => by have := hs₀ r _ hr; simp at this; omega⟩
    · exact absurd rfl hu2
  · intro k
    fin_cases k
    exact ⟨2, 0, 1, rfl, rfl, by decide, by decide, rfl⟩
  · intro v hv
    fin_cases v
    · exact absurd ⟨true, by decide⟩ (hv 2)
    · exact absurd ⟨false, by decide⟩ (hv 2)
    · exact ⟨1, 0, by simp⟩

/-- With the right operand in `r₀` and the left one in `r₁`, the reversed instruction
`r₀ ← r₁ op r₀` computes the root, which the non-commutative machine cannot do in one step. -/
example :
    CommStep (tri 1) (fun r => if r = 0 then some 1 else if r = 1 then some 0 else none)
      (.opRev 0 1) (Function.update
        (fun r => if r = 0 then some 1 else if r = 1 then some 0 else none) 0 (some 2)) ∧
    ¬ ∃ s', Step (tri 1) (fun r => if r = 0 then some 1 else if r = 1 then some 0 else none)
      (.op 0 1) s' := by
  refine ⟨⟨2, 0, 1, rfl, rfl, by decide, by decide, rfl⟩, ?_⟩
  rintro ⟨s', v, u, w, hu, hw, hL, hR, -⟩
  simp at hu hw
  subst hu hw
  revert hL hR v
  decide

/-- A vertex without a right operand is never computed: both operation forms need both
operands and a copy only moves a register's content, so the registers only ever hold the leaf
`0`, and the root `1` is never held. -/
private theorem oneArc_infeasible : ¬ CommutativeCodeGenerationUnlimitedRegistersFeasible oneArc := by
  rintro ⟨p, -, s, h0, -, hstep, hroot⟩
  have inv : ∀ (k : ℕ) (hk : k < p.length + 1) r u, s ⟨k, hk⟩ r = some u → (u : ℕ) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk r u h
      by_contra hne
      have hlt := u.isLt
      change _ < 2 at hlt
      have hu : (u : ℕ) = 1 := by omega
      exact h0 r u h ⟨0, by decide⟩ ⟨true, by simp [hu]⟩
    | succ k ih =>
      intro hk r u h
      have hs : CommStep oneArc (s ⟨k, by omega⟩) p[(⟨k, by omega⟩ : Fin p.length)]
          (s ⟨k + 1, hk⟩) :=
        hstep ⟨k, by omega⟩
      revert hs
      generalize p[(⟨k, by omega⟩ : Fin p.length)] = ins
      intro hs
      rcases ins with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
      · change s ⟨k + 1, hk⟩ = Function.update (s ⟨k, by omega⟩) a (s ⟨k, by omega⟩ b) at hs
        rw [hs] at h
        by_cases hra : r = a
        · subst hra; simp at h; exact ih (by omega) _ _ h
        · rw [Function.update_of_ne hra] at h; exact ih (by omega) _ _ h
      · obtain ⟨_, _, _, -, -, -, hR, -⟩ := hs
        simp at hR
      · obtain ⟨_, _, _, -, -, -, hR, -⟩ := hs
        simp at hR
  obtain ⟨k, r, h⟩ := hroot ⟨1, by decide⟩ (by
    rintro w ⟨b, hb⟩
    simp at hb)
  exact absurd (inv k k.2 r _ h) (by decide)

/-- The decision problem accepts the encoding of `tri 1`. -/
example : commutativeCodeGenerationUnlimitedRegistersDec (bitEncode (tri 1)) = true := by
  simp [commutativeCodeGenerationUnlimitedRegistersDec, bitDecode_bitEncode,
    tri_wellFormed 1 (by decide), tri_feasible]

/-- It rejects the encoding of `oneArc`, which no program computes. -/
example : commutativeCodeGenerationUnlimitedRegistersDec (bitEncode oneArc) = false := by
  simp [commutativeCodeGenerationUnlimitedRegistersDec, bitDecode_bitEncode, oneArc_infeasible]

/-- Malformed: an arc listed in both sets, two arcs leaving a vertex in the same set, an
endpoint out of range, or the bound `0`. -/
example : ¬ WellFormed ((3, [(2, 0, true), (2, 0, false)], 5) :
      CommutativeCodeGenerationUnlimitedRegistersInstance) ∧
    ¬ WellFormed ((3, [(2, 0, true), (2, 1, true)], 5) :
      CommutativeCodeGenerationUnlimitedRegistersInstance) ∧
    ¬ WellFormed ((2, [(2, 0, true)], 5) : CommutativeCodeGenerationUnlimitedRegistersInstance) ∧
    ¬ WellFormed (tri 0) := by
  refine ⟨fun h => absurd h.1 (by decide), fun h => absurd h.2.2.2.2.1 (by decide),
    fun h => absurd h.2.1 (by decide), fun h => absurd h.2.2.2.2.2 (by decide)⟩

/-- Malformed: the cycle `0 → 1 → 0`. -/
example : ¬ WellFormed ((2, [(0, 1, true), (1, 0, true)], 5) :
    CommutativeCodeGenerationUnlimitedRegistersInstance) := fun h =>
  h.2.2.1 ⟨0, by decide⟩ (.tail (b := (⟨1, by decide⟩ : Fin 2)) (.single ⟨true, by decide⟩) ⟨true, by decide⟩)

/-- A lone continuation bit is a truncated instance encoding. -/
example : commutativeCodeGenerationUnlimitedRegistersDec [true] = false := by
  have h : bitDecode (α := CommutativeCodeGenerationUnlimitedRegistersInstance) [true] = none := rfl
  simp [commutativeCodeGenerationUnlimitedRegistersDec, h]

end MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters
