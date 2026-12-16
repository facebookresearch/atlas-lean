/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPreservedNatOrder

/-!
# Decode and validate the original RF audit root on TM2

The root must be a vertex of the tree. Compare the decoded natural to the
actual vertex count and reject out-of-range roots before any indexing.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial
open Cslib.Complexity.FramedCNF

variable {K : Type} [DecidableEq K]

/-- **Place the order test on the first seven stacks.**

Source: derived here. -/
def rootOrderStacks (k : Fin 8 ↪ K) : Fin 7 ↪ K where
  toFun i := k (Fin.castLE (by decide : 7 ≤ 8) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 8 => j.val) (k.injective h))

/-- **Validate a raw root and return the canonical word on stack 7.**

Source: derived here. -/
noncomputable def stackAuditRoot (k : Fin 8 ↪ K) : Program K Unit :=
  bind (preservedNatOrder (rootOrderStacks k)) fun ord =>
    if ord = .lt then
      normalizeWord (k 0) (k 7) (k 2) (k.injective.ne (by decide))
        (k.injective.ne (by decide)) (k.injective.ne (by decide))
    else fail

/-- **The actual root-check machine has a linear run bound in the input words.** It compares
decoded values even for noncanonical payloads and consumes the raw root on success.

Source: derived here. -/
theorem stackAuditRoot_run (k : Fin 8 ↪ K) (S : Store K) (n : ℕ)
    (hn : S (k 1) = encodeNat n) (he : ∀ i : Fin 8, 2 ≤ i.val → S (k i) = []) :
    Works (stackAuditRoot k) (7 * (S (k 0)).length + 5 * (S (k 1)).length + 16) S
      (if decodeNat (S (k 0)) < n then
        some ((), setTwo S (k 0) (k 7) [] (encodeNat (decodeNat (S (k 0))))) else none) := by
  let a := k 0
  let b := k 1
  let t := k 2
  let dst := k 7
  let x := decodeNat (S a)
  let B := 7 * (S a).length + 5 * (S b).length + 16
  let A := preservedNatOrder (rootOrderStacks k)
  let P := normalizeWord a dst t (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))
  let C (ord : Ordering) := if ord = .lt then P else fail
  have hA : Works A (5 * ((S a).length + (S b).length) + 13) S
      (some (compare x n, S)) := by
    have h := preservedNatOrder_run (rootOrderStacks k) S
      (he 2 (by decide)) (he 3 (by decide)) (he 4 (by decide)) (he 5 (by decide)) (he 6 (by decide))
    change Works A (5 * ((S a).length + (S b).length) + 13) S
      (some (compare x (decodeNat (S b)), S)) at h
    simpa only [show S b = encodeNat n from hn, decode_encodeNat] using h
  change Works (bind A C) B S _
  by_cases h : x < n
  · have hc : compare x n = .lt := Nat.compare_eq_lt.mpr h
    have hP := normalizeWord_run a dst t (k.injective.ne (by decide)) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) S (he 2 (by decide))
    have hP' : Works (C (compare x n)) (2 * (S a).length + 3) S
        (some ((), setTwo S a dst [] (encodeNat x))) := by
      simpa only [C, hc, ite_true, show S dst = [] from he 7 (by decide), List.append_nil,
        normalizeNat_eq_encode_decode] using hP
    have hRun := bind_some (q := C) hA hP'
    have htime : 5 * ((S a).length + (S b).length) + 13 + (2 * (S a).length + 3) ≤ B := by
      dsimp only [B]; omega
    simpa only [show decodeNat (S (k 0)) < n from h, ite_true] using hRun.mono htime
  · have hc : compare x n ≠ .lt := fun heq => h (Nat.compare_eq_lt.mp heq)
    have hP : Works (C (compare x n)) 1 S none := by
      simpa only [C, ite_eq_right hc] using fail_run (α := Unit) S
    have hRun := bind_some (q := C) hA hP
    have htime : 5 * ((S a).length + (S b).length) + 13 + 1 ≤ B := by dsimp only [B]; omega
    simpa only [ite_eq_right (show ¬decodeNat (S (k 0)) < n from h)] using hRun.mono htime

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
