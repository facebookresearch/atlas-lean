/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackBinarySize
import CSLibExt.Algorithms.Lean.Approximation.KnapsackDensityHalf
import CSLibExt.Algorithms.Lean.Approximation.KnapsackFPTAS
import CSLibExt.Algorithms.Lean.Approximation.MaxCutConditionalProbability
import Mathlib.Data.List.Sort

/-! # Two executable capstones: knapsack and the triangle cut

Read the wire words, run the library algorithms, then check the complete records in Lean.
The knapsack decoder is a teaching client, not part of the FPTAS cost. The graph format
here is for three unit-weight vertices, not a general graph encoding.
-/

namespace AtlasTeaching.EconCS.Capstones

open Cslib.Algorithms.Lean.TimeM.Knapsack
open MetaMathlibExt.BitstringEncoding

private def bits (s : String) : List Bool := s.toList.map (· == '1')

/-- The 65-bit framed positive accuracy, capacity and item list. -/
def halfWord : List Bool := bits "11111010110101011011111111101110110111011111011110111011111011110"

structure KnapReport where
  wireBits : Nat
  instanceBits : Nat
  prefixValue : Nat
  singletonValue : Nat
  fractionalValue : ℚ
  guardedValue : Nat
  capacityValue : Nat
  capacityEvents : Nat
  profitValue : Nat
  profitWitness : List Nat
  scaledValue : Nat
  scaledWitness : List Nat
  scaledInstructions : Nat
  deriving Repr, DecidableEq

/-- Decode an input in the stated positive-accuracy domain. Keep original positions in each
witness so equal items do not become interchangeable. -/
def runKnapsack (word : List Bool) : Option KnapReport := do
  let ((a, b), (capacity, raw)) ← (bitDecode word : Option ((Nat × Nat) × Nat × List (Nat × Nat)))
  -- Only reduced, positive accuracies at most one are in the capstone's input convention.
  guard (0 < a && a ≤ b && a.gcd b == 1)
  let ε := (a : ℚ) / b
  let items : List Item := raw.map fun (w, v) => ⟨w, v⟩
  let dense := solve items capacity
  let exact := ProfitDP.solve items capacity
  let scaled := FPTAS.approx ε items capacity
  let witness (chosen : Finset (Fin items.length)) :=
    ((List.finRange items.length).filter (· ∈ chosen)).map Fin.val
  return ⟨word.length, (encodeInstance items capacity).length,
    totalValue items (greedyPrefix items capacity), totalValue items (bestSingleton items capacity),
    fracValue items (fracGreedy items ℚ capacity), (densityHalf items capacity).value,
    dense.ret.value, dense.time, exact.ret.value, witness exact.ret.chosen,
    scaled.ret.value, witness scaled.ret.chosen, scaled.time⟩

/-- This is the actual library encoding, including its accuracy frame, not a convenient fixture
with the same length. -/
theorem halfWord_encoding : halfWord = FPTAS.encodeInput (1 / 2) [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4 := by
  decide +kernel

/-- A single decoded input runs five methods. Capacity-table events and scheme instructions
are counts in different models. The fractional answer is the retained-item relaxation. -/
theorem caseA : runKnapsack halfWord =
    some ⟨65, 54, 5, 5, 13 / 2, 5, 6, 18, 6, [1, 2], 5, [0], 520⟩ := by
  decide +kernel

/-- Changing only the accuracy selects the two light items. -/
example : (runKnapsack (FPTAS.encodeInput (1 / 10) [⟨3, 5⟩, ⟨2, 3⟩, ⟨2, 3⟩] 4)).map
    (fun r => (r.scaledWitness, r.scaledValue)) = some ([1, 2], 6) := by decide +kernel

/-- Reject a noncanonical accuracy `2/4`, zero accuracy, and a truncated input instead of
normalizing an unrelated wire representation and quoting its bit length. -/
example : runKnapsack (bitEncode
      (((2, 4), (4, [(3, 5)])) : (Nat × Nat) × Nat × List (Nat × Nat))) = none ∧
    runKnapsack (FPTAS.encodeInput 0 [] 4) = none ∧ runKnapsack [] = none := by
  decide +kernel

open Cslib.Algorithms.Lean.MaxCut

private def graph3 (ab ac bc : Bool) : SimpleGraph (Fin 3) where
  Adj i j := [(0, 1, ab), (1, 0, ab), (0, 2, ac), (2, 0, ac), (1, 2, bc), (2, 1, bc)].contains
    (i.val, j.val, true)
  symm := ⟨by intro i j; fin_cases i <;> fin_cases j <;> simp_all⟩
  loopless := ⟨by intro i; fin_cases i <;> simp⟩

private instance (ab ac bc : Bool) : DecidableRel (graph3 ab ac bc).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ = true))

structure CutReport where
  wordBits : Nat
  mean : ℚ
  emptyCount : Nat
  cutBits : List Bool
  trace : List ℚ
  weight : ℚ
  accepted : Bool
  optimum : ℚ
  deriving Repr, DecidableEq

/-- Read the framed `3`, then exactly the bits for the unordered pairs 01, 02 and 12.
Enumerate all eight cuts for the mean and the number that are empty. -/
def runCut (word : List Bool) : Option CutReport := do
  let header := delimit (Computability.encodeNat 3)
  guard (word.take header.length == header)
  let [ab, ac, bc] := word.drop header.length | none
  let G := graph3 ab ac bc
  let w (_ : Sym2 (Fin 3)) := (1 : ℚ)
  let c := conditionalCut G w [0, 1, 2]
  return ⟨word.length, (∑ x : Fin 3 → Bool, cutWeight G w x) / 8,
    (Finset.univ.filter fun x : Fin 3 → Bool => cutWeight G w x = 0).card,
    (List.finRange 3).map c.assignment, c.trace, cutWeight G w c.assignment, c.check G w,
    maxCutWeight G w⟩

/-- From the unit triangle's input word to its assignment and certificate. The checker
validates the assignment, not the trace; here both are obtained from the same run. -/
theorem caseB : runCut (bits "11110111") =
    some ⟨8, 3 / 2, 2, [false, true, false], [3 / 2, 3 / 2, 2, 2], 2, true, 2⟩ := by
  decide +kernel

/-- Flipping all three edge bits produces the empty graph, not the triangle. Extra bits and
truncated words are rejected instead of being silently ignored. -/
example : (runCut (bits "11110000")).map CutReport.optimum = some 0 ∧
    runCut (bits "111101111") = none ∧ runCut (bits "1111011") = none := by decide +kernel

#eval runKnapsack halfWord
#eval runCut (bits "11110111")

end AtlasTeaching.EconCS.Capstones
