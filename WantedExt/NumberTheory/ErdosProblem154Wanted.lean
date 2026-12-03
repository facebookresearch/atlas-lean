/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 154
-/
module

public import MathlibExt.Combinatorics.Additive.Sidon
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.UniformSpace.Real
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter
open scoped Pointwise

namespace MathlibExt.NumberTheory.ErdosProblem154Wanted

/-! Source record `FC-ErdosProblem154`, ported from FormalConjectures
`ErdosProblems/154.lean` (`theorem erdos_154` and its Lindström variant)
and checked against erdosproblems.com/154. `Set.IsSidon` is MathlibExt's;
`Real.sqrt` and `nhds`-limits are Mathlib's. The `answer(True)` wrapper is
elaborated to the direct claim. Status: resolved true (both; Kolountzakis
strengthening Lindström). -/

open Classical in
/-- Sumsets of dense Sidon sequences equidistribute mod `m`, with
Lindström's theorem for the sets themselves. -/
def conjecture : Prop :=
  (∀ (m : ℕ) (_hm : 2 ≤ m) (N : ℕ → ℕ) (A : ℕ → Finset ℕ),
    Tendsto (fun k => (N k : ℝ)) atTop atTop →
    (∀ k, ∀ x ∈ A k, x ≤ N k) →
    (∀ k, (A k : Set ℕ).IsSidon) →
    Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1) →
    ∀ i < m, Tendsto
      (fun k => (((A k + A k).filter (fun s => s % m = i)).card : ℝ) / ((A k + A k).card : ℝ))
      atTop (nhds (1 / m))) ∧
  (∀ (m : ℕ) (_hm : 2 ≤ m) (N : ℕ → ℕ) (A : ℕ → Finset ℕ),
    Tendsto (fun k => (N k : ℝ)) atTop atTop →
    (∀ k, ∀ x ∈ A k, x ≤ N k) →
    (∀ k, (A k : Set ℕ).IsSidon) →
    Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1) →
    ∀ i < m, Tendsto
      (fun k => (((A k).filter (fun a => a % m = i)).card : ℝ) / Real.sqrt (N k))
      atTop (nhds (1 / m)))

/--
Resolved true: Both conjuncts hold. Kolountzakis's Theorem 2: for a B2 (Sidon) set A in {1..N}
with |A| >= N^{1/2} - l(N), l = o(N^{1/2}), and m = o(N^{1/2}), the residue counts satisfy |a(x)
- k/m| <= C N^{1/4} l^{1/2} m^{-1/2} = o(N^{1/2}) for fixed m. That is the second (Lindstrom)
conjunct with |A| ~ sqrt(N). A shift by 1 handles the Lean range {0..N}. The first conjunct (A+A
equidistributes relative to |A+A|) follows, because Sidon sums are distinct and |A+A| =
|A|(|A|+1)/2. The problem list records the sumset deduction as immediate, and Lean proofs of
both upstream statements are linked from formal-conjectures. This records external mathematics;
no external Lean proof was replayed or imported by this migration. Source: M. N. Kolountzakis,
On the uniform distribution in residue classes of dense sets of integers with distinct sums,
arXiv:math/9808061 (J. Number Theory 76 (1999)), https://arxiv.org/abs/math/9808061; Erdos
Problems #154, https://www.erdosproblems.com/154; formal-conjectures ErdosProblems/154.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/154.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem154`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem154Wanted
