/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostInitWireChain

/-!
# The complete canonical wire-row phase

Initialize the boundary addresses from the already computed ring count and schedule, then print
all wire rows with their original indices. The result keeps the final output base, the width, and
the previous edge-list prefix. No unrelated variables' data are changed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords
open ClausePreparation

variable {K : Type} [DecidableEq K]

/-- Run the initialization and the complete ordered wire traversal. -/
noncomputable def emitAllWireRows (l : Fin 22 ↪ K) : Program K Unit :=
  bind (initWireChain l) (fun _ => emitWireChain l)

/-- The polynomial bound in the generated width, operand bounds and schedule word. -/
def allWireRowsBound (base q layers N L : ℕ) : ℕ :=
  2 * base + 8 * q + 12 + (layers + 1) * (interiorGapBound q N L + 2)

/-- After a complete scan only these named results and the consumed input registers may differ. -/
def WireFrameFree (l : Fin 22 ↪ K) (k : K) :=
  (∀ i : Fin 6, k ≠ l (Fin.castLE (by decide) i)) ∧ k ≠ l 15 ∧ k ≠ l 20 ∧ k ≠ l 21

/-- The actual run emits the entire wire block in canonical order and yields the exact base. -/
theorem emitAllWireRows_run (l : Fin 22 ↪ K) (S : Store K) {n : ℕ} (φ : TriangleFormula n)
    (N L : ℕ) (hIn : WireChainInput l S φ.ringVertexCount φ.apexNetwork.schedule)
    (hN : φ.apexOutputBase ≤ N) (hq : φ.apexPorts.length ≤ N) (hL : (S (l 20)).length ≤ L) :
    ∃ T, Works (emitAllWireRows l)
        (allWireRowsBound φ.ringVertexCount φ.apexPorts.length φ.apexNetwork.schedule.length N L)
        S (some ((), T)) ∧ T (l 3) = cnt true φ.apexOutputBase ∧ T (l 20) = [] ∧
      (∀ k ∈ finishedGapScratch l, T k = []) ∧
      T (l 15) = (bitEncode φ.numberedWireRows).reverse ++ S (l 15) ∧
      (∀ k, WireFrameFree l k → T k = S k) := by
  let q := φ.apexPorts.length
  let base := φ.ringVertexCount
  let schedule := φ.apexNetwork.schedule
  obtain ⟨A, hInit, hReady, hRows, hFrame⟩ := initWireChain_run l S base schedule hIn
  have hBase : base ≤ N := by
    have h : base ≤ φ.apexOutputBase := by
      unfold TriangleFormula.apexOutputBase
      dsimp [base]
      omega
    exact h.trans hN
  have hA : (A (l 20)).length ≤ L := by
    rw [hReady.suffix, ← hIn.scheduleWord]
    exact hL
  have hNb : base + q + schedule.length * (q - 1) ≤ N := hN
  obtain ⟨T, hWire, htBase, htEnd, htScratch, htWord, htFrame⟩ :=
    emitWireChain_run l A (base, q, q) (base + q) (q - 1) N L schedule hReady
      ⟨hBase, hq, hq⟩ hNb (by omega) hq hA
  have hRun := bind_some (q := fun _ => emitWireChain l) hInit hWire
  refine ⟨T, hRun, htBase, htEnd, htScratch, ?_, ?_⟩
  · change T (l 15) = (bitEncode (wireChainRows φ.wireInitialLeft φ.wireInitialRightBase
      φ.wireStride φ.apexNetwork.schedule)).reverse ++ A (l 15) at htWord
    rw [φ.wireChainRows_numbered_eq, hRows] at htWord
    exact htWord
  · intro k hk
    exact (htFrame k hk.1 hk.2.1 hk.2.2.1).trans
      (hFrame k (hk.1 1) (hk.1 2) (hk.1 3) hk.2.2.2)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
