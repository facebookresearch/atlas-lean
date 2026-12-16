/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGraphPolynomial
public import CSLibExt.Computability.Complexity.Karp.Sat3Then
public import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# Polynomial-time hardness of zero-cost Eulerian circuits at degree eight

The width-checked canonical 3SAT encoder emits the loopless edge-indexed reduction graph of
maximum degree eight. Every well-marked nonempty formula is compiled by the verified bounded
stack-program passes: initialize variable rings, label clause connections, generate the fixed
switch schedule, print wires, spokes and caps, print the sparse cost table, and frame the
canonical tuple. An empty prepared formula writes a fixed yes-instance. Malformed inputs and
width rejection write an invalid target word. The SAT-to-3SAT reduction gives the SAT result.

The construction follows the variable and clause gadgets of the source. Bounded-width clause
preparation, indexed parallel edges, subdivided connectors, and a fixed switch network make the
construction's exact ordered encoding and polynomial runtime explicit in Lean.

## References

* [J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn,
  *DNA origami and the complexity of Eulerian circuits with turning costs*
  (§3.3, Theorem 1, and §5.2, Theorem 4 and Figure 8)][ellisMonaghan2013turningCosts]
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.CookLevin Cslib.Logic.LegacyPL Cslib.Complexity.SatVerifier Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding StackWords
open Machine ClausePreparation

-- The decoded continuation also specifies the width-rejected output.
def formulaTurningCostBits (φ : CNF) : List Bool :=
  if h : is3 φ = true then preparedGraphWord (prepareTriangles φ (width_of_is3 h)) else []

-- The host continuation begins at the actual tokenizer's width marker.
noncomputable def turningCostContinuation : GraphCode := fromMarked graphPrepLayout emitGraph

-- The RunLe contracts bound every formula branch by the same token-length polynomial.
theorem turningCostContinuation_runs (φ : CNF) :
    turningCostContinuation.Runs (graphPipelineBound (toks φ).length)
      (Function.update (fun _ => []) (0 : GraphReg) (SatTokenWords.widthOut φ))
      (fun _ S => S 28 = formulaTurningCostBits φ) := by
  have hg (ψ : CNF) (hw : is3 ψ = true) :
      ∃ S, StackProgram.Code.Partial.Works emitGraph
          (emitGraphBound (graphSizeMajorant (graphPreparedLimit (toks ψ).length)))
          (graphInputStore graphPrepLayout ψ) (some ((), S)) ∧ S 28 = formulaTurningCostBits ψ := by
    have hPrep : (bitEncode (prepareFormula ψ)).length ≤ graphPreparedLimit (toks ψ).length :=
      (preparedFormulaWord_length_le ψ (width_of_is3 hw)).trans
        (Nat.mul_le_mul_left _ (SatTokenWords.framed_length_le ψ))
    have hLimits := graphWholeLimits_of_prepared ψ (width_of_is3 hw) _ hPrep
    obtain ⟨S, hRun, hv⟩ := emitGraph_run ψ (width_of_is3 hw) _ hLimits
    exact ⟨S, hRun, by simpa only [formulaTurningCostBits, dite_eq_left hw] using hv⟩
  have h := fromMarked_run graphPrepLayout (28 : GraphReg) emitGraph formulaTurningCostBits
    (fun n => emitGraphBound (graphSizeMajorant (graphPreparedLimit n))) hg φ
  refine h.weaken le_rfl (fun _ S hout => ?_)
  by_cases hw : is3 φ = true
  · simpa only [ite_eq_left hw] using hout
  · simpa only [ite_eq_right hw, formulaTurningCostBits, dite_eq_right hw] using hout

-- The abstract transformation is the tokenizer and the bounded continuation's exact output.
theorem sat3TurningCostBits_eq_pipeline : sat3TurningCostBits =
    fun x => ((decodeCNF x).map formulaTurningCostBits).getD [] := by
  funext x
  cases h : decodeCNF x with
  | none => simp only [sat3TurningCostBits, prepareTriangleBits, h,
      Option.map_none, Option.getD_none]
  | some φ =>
    by_cases hw : is3 φ = true <;>
      simp [sat3TurningCostBits, prepareTriangleBits, h, formulaTurningCostBits, hw,
        preparedGraphWord]

/-- **Polynomial time for the degree-eight turning-cost encoder.** The canonical bitstring
transformation from 3SAT is implemented by a polynomially bounded TM2 computation, including
on rejected encodings and formulas without any prepared triangles. The construction is composed
with the canonical SAT tokenizer.

Source: derived here. -/
theorem isPolyTime_sat3TurningCostBits : IsPolyTime sat3TurningCostBits := by
  obtain ⟨hm, P, hP⟩ := graphPipelineBound_certificate
  rw [sat3TurningCostBits_eq_pipeline]
  exact Sat3Then.isPolyTime_of_runs turningCostContinuation 0 28 (List.finRange 171)
    (List.nodup_finRange _) List.mem_finRange formulaTurningCostBits graphPipelineBound
    hm P hP turningCostContinuation_runs

/-- **3SAT reduces to the zero-cost problem on maximum degree eight.** The canonical bitstring
encoder is polynomial-time and preserves acceptance on every input.

Source: [J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn,
*DNA origami and the complexity of Eulerian circuits with turning costs*
(§5.2, Theorem 4)][ellisMonaghan2013turningCosts]. -/
theorem sat3Dec_polyManyOneRed_zeroOneEulerianTurningCostMaxDegreeEightDec :
    Cslib.Complexity.PolyManyOneRed sat3Dec zeroOneEulerianTurningCostMaxDegreeEightDec := by
  refine ⟨sat3TurningCostBits, isPolyTime_sat3TurningCostBits, fun x => ?_⟩
  have h := sat3TurningCostBits_accepts_iff x
  cases hs : sat3Dec x <;> cases ht : zeroOneEulerianTurningCostMaxDegreeEightDec
    (sat3TurningCostBits x) <;> simp_all

/-- **SAT reduces to the zero-cost problem on maximum degree eight.** There is a
polynomial-time many-one reduction from SAT to `zeroOneEulerianTurningCostMaxDegreeEightDec`,
the zero-cost Eulerian circuit problem with turning costs in $\{0, 1\}$ on multigraphs of maximum
degree at most $8$, that preserves the answer on every bitstring.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Observation 1
(Section 3) and Theorem 4 (Section 5). -/
theorem satDec_polyManyOneRed_zeroOneEulerianTurningCostMaxDegreeEightDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
      zeroOneEulerianTurningCostMaxDegreeEightDec :=
  satDec_polyManyOneRed_sat3Dec.trans
    sat3Dec_polyManyOneRed_zeroOneEulerianTurningCostMaxDegreeEightDec

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
