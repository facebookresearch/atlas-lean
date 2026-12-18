/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecision
import CSLibExt.Complexity.NPComplete.EulerianTurningCostHardness.Internal.Machine
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to the zero-cost Eulerian circuit problem with 0/1 turning costs

This module proves that SAT (`Cslib.CookLevin.satDec`) has a polynomial-time many-one reduction
to `zeroOneEulerianTurningCostDec`: given a loopless Eulerian multigraph with turning costs in
$\{0, 1\}$, is there an Eulerian circuit of turning cost $0$?

## Proof sketch

The reduction is the composite of two reductions.

* SAT belongs to NP, so it reduces to dense CNF-SAT (`Cslib.Complexity.DenseSAT.denseSatDec`),
  to which every problem in NP reduces.
* Dense CNF-SAT reduces to the zero-cost problem by a flower construction. Let $\varphi$ be a
  dense CNF formula with $m$ clauses, each of length at most $W$, where $W$ is the length of the
  input plus one. The multigraph has an apex vertex $0$, a vertex $j + 1$ for each variable
  $x_j$ with $j < W$, and a vertex $W + 1 + c$ for each clause $c < m$. Around the vertex of
  $x_j$ lies a closed sequence of edges: for each clause in which $x_j$ occurs, in clause order,
  a petal, that is, two parallel edges to the vertex of the clause, and between cyclically
  consecutive petals two edges to the apex when the two occurrences have the same sign and one
  edge when they have opposite signs (two apex edges when $x_j$ occurs nowhere). Every pairing
  of two edges at the vertex of $x_j$ that are not cyclically consecutive in this sequence costs
  $1$; every other pairing costs $0$. The sequence has even length, so a zero-cost circuit pairs
  the edges at the vertex of $x_j$ by one of the two perfect matchings of cyclically consecutive
  edges. One of them
  joins the two edges of each petal of a positive occurrence and splits the petal of each
  negative occurrence, joining each of its edges to an apex edge; the other does the opposite.
  Read the matching that splits the petals of the positive occurrences as $x_j$ true and the
  other as $x_j$ false. The petals split are then those of the true literals, and each links its
  clause vertex to the apex. A zero-cost Eulerian circuit exists exactly when every clause vertex
  is linked to the apex, that is, when every clause has a true literal.

The map from a bit string to the canonical encoding of its instance runs in polynomial time: a
multi-stack Turing machine writes the instance with numbers in unary, repeated halving scans
convert them to binary, and a last scan frames the canonical encoding.

## Deviations from the source

The source reduces from 3-SAT, and its construction (Section 3.1) joins each variable to its
clauses through triangles. Here each occurrence is instead a pair of parallel edges between the
variable vertex and the clause vertex, and the reduction starts from dense CNF-SAT, whose clauses
may have any length, rather than from 3-SAT.

## References

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Proposition 1 and
Theorem 1 (Section 3).
-/

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open MetaMathlibExt BitstringEncoding SatReduction

/-- Dense CNF-SAT reduces to the zero-cost problem through the flower instance. -/
private theorem denseSatDec_polyManyOneRed_zeroOne :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.DenseSAT.denseSatDec
      zeroOneEulerianTurningCostDec := by
  refine ⟨fun x => bitEncode (inst (Cslib.Complexity.DenseSAT.decodeCNF x) (x.length + 1)),
    Machine.isPolyTime_bitEncode_inst_decodeCNF, fun x => ?_⟩
  have hW : ∀ c ∈ Cslib.Complexity.DenseSAT.decodeCNF x, c.length ≤ x.length + 1 := by
    intro c hc
    have := Cslib.Complexity.DenseSAT.length_le_of_mem_decodeAux x [] c hc
    simp only [List.length_nil, zero_add] at this
    omega
  have h := isZeroOne_and_isYes_inst_iff _ _ hW (Nat.succ_pos _)
  classical
  simp only [Cslib.Complexity.DenseSAT.denseSatDec, zeroOneEulerianTurningCostDec,
    bitDecode_bitEncode, Cslib.Complexity.DenseSAT.SAT]
  exact decide_eq_decide.mpr h.symm

/-- **SAT reduces to ZERO-COST EULERIAN CIRCUIT WITH 0/1 TURNING COSTS.** There is a
polynomial-time many-one reduction from SAT to `zeroOneEulerianTurningCostDec` that preserves
the answer on every bitstring.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Proposition 1 and
Theorem 1 (Section 3). -/
public theorem satDec_polyManyOneRed_zeroOneEulerianTurningCostDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec zeroOneEulerianTurningCostDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    denseSatDec_polyManyOneRed_zeroOne

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
