/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Reduction.KernelToAdvice
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Machine.WordList

/-!
# Polynomial kernels and advice for the closest permutation problems

`closest_kernel_implies_advice` states that a polynomial decision kernel for CLOSEST, for any one
of the five metrics, gives `NP ⊆ coNP/poly`. It is proved here, with no hypothesis beyond the
kernel and without assuming the compression theorem of Fortnow and Santhanam. The proof has these
parts, all in `Internal/`:

* `Semantics` and `Reduction`: a satisfiability instance, as a dense CNF, becomes a CLOSEST
  instance. The rows are forcing rows that make the closest word a cube vertex, and one row per
  clause. For the four move metrics a retraction onto the cube of block moves gives the equivalence.
  For `.breakpoint`, whose count here is the ordered one of the framed words, a separate ladder
  encoding (`BreakpointLadder`, `FifthMetricCnf`) proves the same equivalence for this
  definition, and not for the source's unordered count.
* `OrCompose`: `t` CNFs are combined into one by selector tags. The result is satisfiable
  exactly when one of them is.
* `HalvingCover`, `CompressionAdvice`, `KernelToAdvice`: a kernel compresses the combined
  instance of `t` inputs, so a halving argument yields a polynomial-size list of short advice
  words, and a polynomial-time verifier gives membership in `coNP/poly`.
* `Machine`: the row maps, the composition and the word-list decoder are polynomial-time, by finite
  scans and an index loop over the blocks of a string, built on `IsPolyTime.iterate_from`.

Source: L. Cunha, I. Sau and U. Souza, *On the complexity of the median and closest
permutation problems*, arXiv:2311.17224 v1, published as doi:10.1186/s13015-024-00269-z. The
statement for the four move metrics is the source's; see `PermutationConsensus` for how the
breakpoint metric here differs.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)
open MetaMathlibExt.ComplexityTheory

/-- A polynomial decision kernel maps the input in polynomial time to a valid instance
of the same problem with the same yes/no answer. Both its entire binary size and its
new numerical budget are polynomial in the original budget. A nondecoding word has
parameter zero. The map has no access to a solution or to an oracle for the optimum. -/
def HasPolynomialKernel (m : Metric) (o : Objective) : Prop :=
  ∃ (K : List Bool → Instance) (p : Polynomial ℕ), IsPolyTime K ∧ ∀ w,
    let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
    let out := K w
    wellFormed out.1 = true ∧ language m o none w = accepts m o none out ∧
      (bitEncode out).length ≤ p.eval d ∧ out.2 ≤ p.eval d

open KernelToAdvice ClosestSearch Machine in
/-- For each of the five CLOSEST decisions, a polynomial kernel for the radius implies
`NP ⊆ coNP/poly`. This is not an unconditional impossibility result, and does not rule
out the fixed-parameter algorithms. The source states this for its four move metrics and its
own breakpoint distance; for `.breakpoint`, whose count differs from the source's, it is stated
here without a source. -/
theorem closest_kernel_implies_advice (m : Metric) :
    HasPolynomialKernel m .closest →
      Cslib.Complexity.NP ⊆
        WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted.coNPPoly := by
  rintro ⟨K, p, hKp, hK⟩ A hA
  have hK' : ∀ w, language m .closest none w = accepts m .closest none (K w) ∧
      (bitEncode (K w)).length ≤
        p.eval (((bitDecode (α := Instance) w).map Prod.snd).getD 0) :=
    fun w => ⟨(hK w).2.1, (hK w).2.2.1⟩
  cases m with
  | moves k =>
    exact coNPPoly_of_compression (.moves k) K p hKp hK' closestInstMoves
      isPolyTime_closestInstMoves (accepts_closestInstMoves_iff k) closestInstMoves_radius
      isPolyTime_decodeWordsFn isPolyTime_memFn A hA
  | breakpoint =>
    exact coNPPoly_of_compression .breakpoint K p hKp hK' closestInstBreakpoint
      isPolyTime_closestInstBreakpoint accepts_closestInstBreakpoint_iff
      closestInstBreakpoint_radius isPolyTime_decodeWordsFn isPolyTime_memFn A hA

end Cslib.Complexity.PermutationConsensus
