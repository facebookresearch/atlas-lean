/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.InputCheck
public meta import CSLibExt.Computability.Complexity.USTCON.Program.InputCheck

/-! Tests for the input layer and the checks of an instance as terms. `Tm.eval` of a loop costs
exponentially many steps in its round count, so the terms themselves are evaluated only on inputs
of at most two bits; on encoded instances the tests check the position-level reformulations that
the eval lemmas reduce the terms to (`findUp` and `findDown` searches) against the functions of
`USTCON.Input`. -/

namespace Cslib.Complexity.USTCON.Program.InputTests

open Cslib.Complexity.LogReg

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.BitstringSpan Cslib.Complexity.USTCON
open Cslib.Complexity.USTCON.Program Tm

/-- A sample instance. -/
private def x₀ : List Bool := bitEncode ((5, [(0, 1), (1, 2)], 0, 2) : ℕ × List (ℕ × ℕ) × ℕ × ℕ)

/-- Non-canonical numerals: `n` is written `[false]`, `t` is written `[false, true]`. -/
private def x₂ : List Bool := delimit [false] ++ delimit [] ++ delimit [] ++ [false, true]

-- Terms on inputs of at most two bits.
#guard eval wellFormedT [] ![] = (wellFormed []).toNat
#guard eval edgeCountT [] ![] = edgeCount []
#guard eval blockLenT [false, true] ![0, 1, 2] = optEnc (blockLen? [false, true] ⟨0, 1, 2⟩)
#guard eval canonLenT [true, false] ![0, 1, 2] = canonLen [true, false] ⟨0, 1, 2⟩

-- The search reformulations behind the eval lemmas, on encoded instances.
#guard [vertexCountSpan x₀, edgesSpan x₀, sourceSpan x₀, targetSpan x₀, afterEdges x₀].all fun f =>
  blockLen? x₀ f == blockFinish x₀ f (findUp (blockStop x₀ f) 0 f.len)
#guard edgeCount x₀ == (findUp (fun i => (blocksFrom x₀ (edgesSpan x₀) i).len == 0) 0
  (edgesSpan x₀).len).getD (edgesSpan x₀).len
#guard edgeCount x₀ = 2
#guard wellFormed x₀ && wellFormed x₂
#guard (List.range (edgeCount x₀)).all (fun j => (blockLen? x₀ (edgeRest x₀ j)).isSome) ==
  decide (findUp (fun j => !(blockLen? x₀ (edgeRest x₀ j)).isSome) 0 (edgeCount x₀) = none)
#guard [(sourceSpan x₀, vertexCountSpan x₀), (targetSpan x₀, vertexCountSpan x₀),
    (sourceSpan x₀, targetSpan x₀), (targetSpan x₂, vertexCountSpan x₂),
    (vertexCountSpan x₂, targetSpan x₂)].all fun (f, g) =>
  bitsLtBelow (canonBit x₀ f) (canonBit x₀ g) (canonLen x₀ f) ==
    ltFinish (canonBit x₀ g) (findDown (fun i => canonBit x₀ f i != canonBit x₀ g i)
      (canonLen x₀ f)) &&
  bitsEqBelow (canonBit x₀ f) (canonBit x₀ g) (canonLen x₀ f) ==
    decide (findUp (fun i => canonBit x₀ f i != canonBit x₀ g i) 0 (canonLen x₀ f) = none)
#guard fieldLt x₀ (sourceSpan x₀) (vertexCountSpan x₀)
#guard fieldLt x₀ (targetSpan x₀) (vertexCountSpan x₀)
#guard !fieldEq x₀ (sourceSpan x₀) (targetSpan x₀)
#guard !fieldLt x₂ (targetSpan x₂) (vertexCountSpan x₂)
#guard fieldEq x₂ (vertexCountSpan x₂) (targetSpan x₂)

/-- On the sample instance, which decodes to an instance with two edges, the edge count term has
the value `2`. -/
example : eval edgeCountT x₀ ![] = 2 := eval_edgeCountT_of_bitDecode (bitDecode_bitEncode _) _

end Cslib.Complexity.USTCON.Program.InputTests

#print axioms Cslib.Complexity.USTCON.Program.eval_wellFormedT
#print axioms Cslib.Complexity.USTCON.Program.eval_edgeCountT
#print axioms Cslib.Complexity.USTCON.Program.eval_edgeCountT_of_bitDecode
#print axioms Cslib.Complexity.USTCON.Program.eval_srcLtT_of_bitDecode
#print axioms Cslib.Complexity.USTCON.Program.eval_tgtLtT_of_bitDecode
#print axioms Cslib.Complexity.USTCON.Program.eval_srcEqTgtT_of_bitDecode
#print axioms Cslib.Complexity.USTCON.Program.bounded_wellFormedT
#print axioms Cslib.Complexity.USTCON.Program.bounded_edgeCountT
#print axioms Cslib.Complexity.USTCON.Program.bounded_srcLtT
#print axioms Cslib.Complexity.USTCON.Program.bounded_tgtLtT
#print axioms Cslib.Complexity.USTCON.Program.bounded_srcEqTgtT
