/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Amortized update and query cost of a dynamic cell-probe structure
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

universe u

open scoped ENNReal NNReal

abbrev DynamicPrograms (U Q A : Type u) (cells width : ℕ) :=
  PMF (Memory cells width) ×
    (U → PMF (Program cells width Unit)) × (Q → PMF (Program cells width A))

noncomputable def runOperations {U Q A : Type u} {cells width : ℕ}
    (x : DynamicPrograms U Q A cells width) (ops : List (U ⊕ Q)) :
    PMF (Memory cells width × ℕ × Option A) :=
  ops.foldl (fun execution op => execution.bind fun previous =>
    match op with
    | .inl update => (x.2.1 update).map fun program =>
      let r := program.run previous.1
      (r.memory, previous.2.1 + r.probes, none)
    | .inr query => (x.2.2 query).map fun program =>
      let r := program.run previous.1
      (r.memory, previous.2.1 + r.probes, some r.result))
    (x.1.map fun memory => (memory, 0, none))

def logicalState {S U Q : Type u} (initial : S) (update : S → U → S)
    (ops : List (U ⊕ Q)) : S :=
  ops.foldl (fun state op => match op with
    | .inl input => update state input
    | .inr _ => state) initial

noncomputable def expectedProbes {U Q A : Type u} {cells width : ℕ}
    (x : DynamicPrograms U Q A cells width) (ops : List (U ⊕ Q)) : ℝ≥0∞ :=
  ∑' r, runOperations x ops r * (r.2.1 : ℝ≥0∞)

/-- **Dynamic cell-probe structure with amortized update and query costs.** For each
problem size `n : ℕ`, the data consists of a distribution of initial memories, update
programs and query programs, with `cells n ≤ 2 ^ width n`. The logical problem is specified
by `initial n`, `update n` and `answer n`. Updates change the logical state; queries leave
it unchanged. Each operation independently samples a finite deterministic decision tree
from its input's distribution. Sampling its tree before execution models fresh private
randomness during the operation; memory-dependent branching is only through charged reads.
Only cell contents persist, including writes made by queries. Initialization is uncharged.

For every `n` and every fixed finite interleaved sequence `ops`, starting from the initial
memory distribution, the expected total number of probes is at most
`m_u * t_u n + m_q * t_q n`, where `m_u = ops.countP Sum.isLeft` and
`m_q = ops.countP Sum.isRight`. Expectation is the nonnegative extended sum
`∑' r, (runOperations (x n) ops) r * r.2.1`; the costs `t_u n, t_q n : ℝ≥0`
are finite. Every read and write, including repeated accesses, is charged by `Program.run`;
all other computation is free. Deterministic structures are exactly the instance with
point masses `PMF.pure memory`, `fun u => PMF.pure (updateProgram u)` and
`fun q => PMF.pure (queryProgram q)`, so expectation reduces to the actual sequence total.

If `lasVegas = true`, for every size `n`, prefix `ops` and query `q`, every supported
execution of `ops ++ [Sum.inr q]` returns `some (answer n (logicalState (initial n)
(update n) ops) q)` as its last answer. If `lasVegas = false`, there are constants
`c : ℝ` and `n₀ : ℕ`, with `0 < c` and `2 ≤ n₀`, such that for every `n ≥ n₀`,
every fixed prefix and query, that answer has probability at least `1 - n ^ (-c)`.
The exponent and threshold are uniform over sizes, prefixes and queries; the error
guarantee is per query, with probability over initialization and all operation choices.

Sources: M. Pătraşcu and E. D. Demaine, "Logarithmic Lower Bounds in the Cell-Probe Model",
SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041; A. C. Yao,
"Should Tables Be Sorted?", Journal of the ACM 28(3) (1981). The address restriction is
the word-address convention also used by `staticCellProbeStructure`; the independent
operation sampling, finite trees and fixed sequences are explicit modeling conventions. -/
def_wanted dynamicCellProbeStructure (S U Q A : ℕ → Type u)
    (initial : (n : ℕ) → S n) (update : (n : ℕ) → S n → U n → S n)
    (answer : (n : ℕ) → S n → Q n → A n) (cells width : ℕ → ℕ)
    (t_u t_q : ℕ → ℝ≥0) (lasVegas : Bool) :
    { x : (n : ℕ) → DynamicPrograms (U n) (Q n) (A n) (cells n) (width n) //
      (∀ n, cells n ≤ 2 ^ width n) ∧
      (∀ n (ops : List (U n ⊕ Q n)), expectedProbes (x n) ops ≤
        (ops.countP Sum.isLeft : ℝ≥0∞) * (t_u n : ℝ≥0∞) +
        (ops.countP Sum.isRight : ℝ≥0∞) * (t_q n : ℝ≥0∞)) ∧
      (if lasVegas = true then
        ∀ n (ops : List (U n ⊕ Q n)) (q : Q n),
          ∀ r ∈ (runOperations (x n) (ops ++ [Sum.inr q])).support,
            r.2.2 = some (answer n (logicalState (initial n) (update n) ops) q)
      else
        ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
          ∀ n, n₀ ≤ n → ∀ (ops : List (U n ⊕ Q n)) (q : Q n),
            ENNReal.ofReal (1 - (n : ℝ) ^ (-c)) ≤
              (runOperations (x n) (ops ++ [Sum.inr q])).toOuterMeasure
                {r | r.2.2 =
                  some (answer n (logicalState (initial n) (update n) ops) q)}) }

end Cslib.Algorithms.Lean.CellProbe
