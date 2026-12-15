/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskAgreementScan

/-!
# Check the complete original RF mask certificate

On prepared raw tables, the two scans certify `EdgeSide` for exactly the
adjacent oriented pairs, with the original missing-value and bit semantics.
They do not need a particular shape of the graph or any specific tree root.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Treat either a false row or its failure continuation as rejection.
noncomputable def requireMaskScan (test : Program K Bool) : Program K Unit :=
  bind test fun passed => if passed then pure () else fail

private theorem requireMaskScan_run (test : Program K Bool) (C : ℕ) (S : Store K)
    (P : Prop) [Decidable P] (h : CounterRowWorks test C S (decide P)) :
    Works (requireMaskScan test) (C + 1) S (if P then some ((), S) else none) := by
  let next (b : Bool) : Program K Unit := if b then pure () else fail
  by_cases hP : P
  · rw [show decide P = true from decide_eq_true hP] at h
    have hh : Works test C S (some (true, S)) := by
      rcases h with h | ⟨h, _⟩
      · exact h
      · cases h
    rw [ite_eq_left hP]
    exact bind_some (q := next) hh (pure_run () S)
  · rw [show decide P = false from decide_eq_false hP] at h
    rw [ite_eq_right hP]
    rcases h with h | ⟨_, h⟩
    · exact bind_some (q := next) h (fail_run S)
    · exact (bind_none (q := next) h).mono (Nat.le_succ C)

/-- **Check all original RF masks, preserving the prepared input data on success.**

Source: derived here. -/
noncomputable def stackPreparedMasks (k : Fin 36 ↪ K) : Program K Unit :=
  bind (requireMaskScan (stackScanMaskBoundary k)) fun _ =>
    requireMaskScan (stackScanMaskAgreement k)

/-- **The polynomial time bound for the complete mask validation.** The parameters are the
physical vertex count and the original padded mask and canonical key bit lengths.

Source: derived here. -/
def preparedMasksCost (n masks keys : ℕ) : ℕ :=
  (scanFamilyCost n (maskBoundaryCost n masks keys n n n n) 2 + 1) +
    (scanFamilyCost n (maskAgreementCost n masks keys n n n n) 4 + 1)

open Classical in
/-- **Actual bounded run for the original `EdgeSide` family on prepared raw data.** The
machine does not replace the graph, alter the mask index or impose a new witness condition.

Source: derived here. -/
theorem stackPreparedMasks_run (k : Fin 36 ↪ K) (S : Store K) (t : TreeCode)
    (raw : List Bool) (masks : List ℕ) (hraw : bitDecode (α := List ℕ) raw = some masks)
    (h8 : (S (k 8)).length = t.1.length) (h9 : (S (k 9)).length = t.1.length * t.1.length)
    (h10 : S (k 10) = raw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (h11 : S (k 11) = bitEncode (t.2.map undirectedEdgeKey))
    (he : ∀ i : Fin 36, i.val < 8 ∨ 12 ≤ i.val → S (k i) = []) :
    Works (stackPreparedMasks k)
      (preparedMasksCost t.1.length (S (k 10)).length (S (k 11)).length) S
      (if ∀ e : Fin t.1.length × Fin t.1.length, (graph t).Adj e.1 e.2 →
        EdgeSide (graph t) e.1 e.2 {v | audMask masks e v = true}
      then some ((), S) else none) := by
  let P := requireMaskScan (stackScanMaskBoundary k)
  let Q := requireMaskScan (stackScanMaskAgreement k)
  let B := ∀ u v, rawMaskBoundary t masks u v = true
  let A := ∀ u v a b, rawMaskAgreement t masks u v a b = true
  let E := ∀ e : Fin t.1.length × Fin t.1.length, (graph t).Adj e.1 e.2 →
    EdgeSide (graph t) e.1 e.2 {v | audMask masks e v = true}
  let n := t.1.length
  let L := (S (k 10)).length
  let M := (S (k 11)).length
  let cP := scanFamilyCost n (maskBoundaryCost n L M n n n n) 2 + 1
  let cQ := scanFamilyCost n (maskAgreementCost n L M n n n n) 4 + 1
  have hP : Works P cP S (if B then some ((), S) else none) :=
    requireMaskScan_run _ _ S B (stackScanMaskBoundary_run k S t raw masks hraw h8 h9 h10 h11 he)
  have hQ : Works Q cQ S (if A then some ((), S) else none) :=
    requireMaskScan_run _ _ S A (stackScanMaskAgreement_run k S t raw masks hraw h8 h9 h10 h11 he)
  have hE : B ∧ A ↔ E := rawMaskChecks_iff t masks
  change Works (bind P (fun _ => Q)) (cP + cQ) S (if E then some ((), S) else none)
  by_cases h : B
  · rw [ite_eq_left h] at hP
    have hAE : A ↔ E := (and_iff_right h).symm.trans hE
    have h := bind_some (q := fun _ : Unit => Q) hP hQ
    simpa only [hAE] using h
  · rw [ite_eq_right h] at hP
    have he' : ¬ E := fun H => h (hE.mpr H).1
    rw [ite_eq_right he']
    exact (bind_none (q := fun _ : Unit => Q) hP).mono (Nat.le_add_right _ _)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
