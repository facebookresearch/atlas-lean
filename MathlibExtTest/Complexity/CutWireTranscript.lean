/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.CutWireTranscript

open ComplexityTheory.CutMessages

-- The cut driver computes x₀ XOR j₀. Both residual outputs share that driver, but one also
-- reads x₁ and the other reads the selector directly.
private abbrev P := Port 2 1 1 (Fin 3)
private def node (v : Fin 3) : P := .inr (.inr (.inr v))
private def pins (v : Fin 3) (side : Bool) : P :=
  if v = 0 then (if side then .inr (.inr (.inl 0)) else .inr (.inl 0))
  else if !side then .inl 0 else if v = 1 then .inr (.inl 1) else .inr (.inr (.inl 0))
private def op (v : Fin 3) (a b : Bool) := if v = 0 then a != b else a && b
private def output (i : Fin 1 → Bool) := node (if i 0 then 2 else 1)
private def value (x : Fin 2 → Bool) (j : Fin 1 → Bool) (v : Fin 3) :=
  if v = 0 then x 0 != j 0 else (x 0 != j 0) && (if v = 1 then x 1 else j 0)
private def driver (x : Fin 2 → Bool) (j : Fin 1 → Bool) (_ : Fin 1) := value x j 0
private def answer (x : Fin 2 → Bool) (j i : Fin 1 → Bool) :=
  decode pins op (driver x j) j 1 (output i) (dataMessage pins x 1 (output i))

#guard dataMessage pins ![false, true] 1 (node 1) (fun _ ↦ true)
#guard !(dataMessage pins ![false, true] 1 (node 1) (fun _ ↦ false))
#guard !(dataMessage pins ![false, true] 1 (node 2) (fun _ ↦ true))
#guard answer ![true, true] ![false] ![false]
#guard !(answer ![true, true] ![false] ![true])
#guard ∀ x j i, answer x j i = value x j (if i 0 then 2 else 1)
#guard Fintype.card (Fin 3 → Bool) = 8
-- At a data port the decoder reads only the all-false path of the message, here `false`,
-- although the message is `true` on the other path.
#guard !(decode pins op (fun _ ↦ true) ![true] 1 (.inr (.inl 0) : P) (fun p ↦ p 0))

example : ∀ x j i, answer x j i = value x j (if i 0 then 2 else 1) := by
  let src : Fin 1 → Fin 2 ⊕ (Fin 1 ⊕ Fin 3) := fun _ ↦ .inr (.inr 0)
  have hd (i : Fin 1 → Bool) : shallow pins 1 (output i) := by
    cases w : i 0 <;> simp [output, node, w, shallow, Bool.forall_bool, pins]
  have h := simultaneous (h := 1) pins op src output value (by decide) hd
  intro x j i; exact h.2 x j i
