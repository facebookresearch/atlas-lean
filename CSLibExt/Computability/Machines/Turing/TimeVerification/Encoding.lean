/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.TimeVerification.Problems
public import Mathlib.Computability.Encoding
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Encodable.Pi

/-! # Effective binary codes for numbered deterministic transition tables -/

public section

open _root_.Turing (Dir)

namespace Cslib.Turing.TimeVerification

private instance : Encodable Signature :=
  Encodable.ofEquiv (ℕ × ℕ × ℕ) {
    toFun := fun S => (S.inputExtra, S.tapeExtra, S.stateExtra)
    invFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private instance : Encodable Dir :=
  Encodable.ofEquiv Bool {
    toFun := fun d => match d with | .left => false | .right => true
    invFun := fun b => if b then .right else .left
    left_inv := fun d => by cases d <;> rfl
    right_inv := fun b => by cases b <;> rfl }

private abbrev OneData := Σ S : Signature, S.State → Option S.Symbol →
  Option S.Symbol × Dir × S.Control

private abbrev MultiData := Σ S : Signature, Σ k : ℕ, S.State → Option S.Symbol →
  (Fin k → Option S.Symbol) → Option Dir ×
    (Fin k → Option S.Symbol × Option Dir) × S.Control

private instance : Encodable OneTape := Encodable.ofEquiv OneData {
  toFun := fun M => ⟨M.signature, M.transition⟩
  invFun := fun p => ⟨p.1, p.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl }

private instance : Encodable MultiTape := Encodable.ofEquiv MultiData {
  toFun := fun M => ⟨M.signature, M.workCount, M.transition⟩
  invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl }

private def letterBit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by
    obtain ⟨n, h⟩ := i
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl | rfl <;> rfl

private def binaryTables (α : Type) [Encodable α] : Computability.Encoding α (Fin 2) where
  encode x := (Computability.encodeNat (Encodable.encode x)).map letterBit
  decode w := Encodable.decode (Computability.decodeNat (w.map letterBit.symm))
  decode_encode x := by
    have h : (letterBit.symm ∘ letterBit : Bool → Bool) = id :=
      funext fun b => letterBit.symm_apply_apply b
    simp [List.map_map, h]

/-- A fixed effective binary encoding of a numbered one-tape program. It codes the
alphabet and state sizes and the entire finite transition table. Its decoder is a
left inverse; the code does not evaluate any run or consult a time bound.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Decidability” and footnote 5, p. 4.

The source assumes an encoding without prescribing a format. Here we use Mathlib's
finite-function and tuple encodings into `ℕ` and its standard binary translation. -/
def OneTape.encoding : Computability.Encoding OneTape (Fin 2) := binaryTables OneTape

/-- A fixed effective binary encoding of a numbered multi-tape program. It codes the
alphabet and state sizes, number of work tapes, and entire finite transition table.
Its decoder is a left inverse; the code does not evaluate any run or consult a time bound.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Decidability” and footnote 5, p. 4.

The source assumes an encoding without prescribing a format. Here we use Mathlib's
finite-function and tuple encodings into `ℕ` and its standard binary translation. -/
def MultiTape.encoding : Computability.Encoding MultiTape (Fin 2) := binaryTables MultiTape

private def codeEmbedding {α : Type} (E : Computability.Encoding α (Fin 2)) :
    α ↪ List (Fin 2) :=
  ⟨E.encode, fun {_ _} h => Option.some.inj
    ((E.decode_encode _).symm.trans ((congrArg E.decode h).trans (E.decode_encode _)))⟩

/-- Decidability of a set of numbered one-tape programs using the fixed binary table
encoding. This applies to both the fixed-bound and class-bound one-tape problems.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Decidability” and “Definitions of problems”, pp. 4–5.

The binary table encoding is the choice made here. -/
def OneTape.DecidableProblem (yes : Set OneTape) : Prop :=
  DecidableUnder (codeEmbedding OneTape.encoding) yes

/-- Decidability of a set of numbered multi-tape programs using the fixed binary table
encoding. This applies to both the fixed-bound and class-bound multi-tape problems.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Decidability” and “Definitions of problems”, pp. 4–5.

The binary table encoding is the choice made here. -/
def MultiTape.DecidableProblem (yes : Set MultiTape) : Prop :=
  DecidableUnder (codeEmbedding MultiTape.encoding) yes

end Cslib.Turing.TimeVerification
