/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.ViolatorSpace
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A Seidel-type algorithm for violator spaces -/

@[expose] public section

open scoped NNReal ENNReal

namespace ViolatorSpace.Seidel

/-- A completed call, with counts over its entire recursion tree.
Depth counts recursive edges; the initial call has depth zero. -/
structure Result (α : Type*) where
  basis : Finset α
  violationTests : ℕ
  basisComputations : ℕ
  depth : ℕ
  largestBasisInput : ℕ

/-- Scan one random ordering. The prefix passed to a recursive call includes the
constraint just tested. The reversed accumulator makes each prefix update constant-time. -/
noncomputable def scan {α : Type*} [DecidableEq α]
    (test : Finset α → α → Bool)
    (recurse : List α → Finset α → PMF (Option (Result α)))
    (W : Finset α) (seenRev : List α) : List α → Result α → PMF (Option (Result α))
  | [], r => PMF.pure (some r)
  | f :: rest, r =>
    let seenRev' := f :: seenRev
    let tested := { r with violationTests := r.violationTests + 1 }
    if test r.basis f then
      (recurse seenRev'.reverse (W ∪ r.basis ∪ {f})).bind fun child =>
        match child with
        | none => PMF.pure none
        | some s =>
          scan test recurse W seenRev' rest
            { basis := s.basis
              violationTests := tested.violationTests + s.violationTests
              basisComputations := r.basisComputations + s.basisComputations
              depth := max r.depth (s.depth + 1)
              largestBasisInput := max r.largestBasisInput s.largestBasisInput }
    else
      scan test recurse W seenRev' rest tested

/-- The bounded-depth form of solveVS. Each call independently samples a uniform
permutation and computes a basis of its witnesses. An exhausted budget or an oversized
oracle input gives `none`; the wanted result excludes these outcomes at budget `δ + 1`.
The basis oracle is defined only for sets of at most `δ * (δ + 1)` constraints. -/
noncomputable def solveVS {α : Type*} [DecidableEq α] (δ : ℕ)
    (test : Finset α → α → Bool)
    (basisOf : (X : Finset α) → X.card ≤ δ * (δ + 1) → Finset α) :
    ℕ → List α → Finset α → PMF (Option (Result α))
  | 0, _, _ => PMF.pure none
  | fuel + 1, H, W =>
    if hW : W.card ≤ δ * (δ + 1) then
      (Cslib.Algorithms.Lean.TimeM.uniformPermutation H).bind fun order =>
        scan test (solveVS δ test basisOf fuel) W [] order
          { basis := basisOf W hW
            violationTests := 0
            basisComputations := 1
            depth := 0
            largestBasisInput := W.card }
    else
      PMF.pure none

/-- Failure has infinite cost, so an expectation bound cannot hide a failed run. -/
noncomputable def expectedCount {α : Type*} (law : PMF (Option (Result α)))
    (count : Result α → ℕ) : ℝ≥0∞ :=
  law.expectENN fun outcome =>
    match outcome with
    | none => ⊤
    | some r => (count r : ℝ≥0∞)

/-- Work at fixed operation prices, including bookkeeping. For fixed dimension,
these prices absorb witness-set operations. Linear-time shuffles and prefix reversals
are charged to the scans; a reversed prefix is traversed by its recursive call. -/
def work {α : Type*} (testCost basisCost : ℕ) (r : Result α) : ℕ :=
  testCost * r.violationTests + basisCost * r.basisComputations

/-- **A Seidel-type algorithm for violator spaces.** On a finite ground type of `n`
constraints and combinatorial dimension `δ`, correct violation and small-set basis
oracles give solveVS a basis of the ground set from empty witnesses. Every basis input
contains the current witnesses (it is exactly that set). On a violation at `fᵢ`, the
algorithm recurses on the inclusive prefix with witnesses `W ∪ Bᵢ₋₁ ∪ {fᵢ}`, independently
reordering that prefix. Recursion depth is at most `δ`, and basis inputs have size at most
`δ * (δ + 1)`. The returned minimal basis need not contain all witnesses.

For positive dimension and `n ≥ 1`, expected violation tests are
`O(δ^(δ + 1) * n)` and expected basis computations are
`O(1 + (δ * log n)^δ)`, with a constant uniform over dimensions and instances.
At dimension zero every basis is empty, no constraint violates it, and the run makes
exactly `n` tests and one basis computation. For fixed dimension and fixed primitive
prices, the charged work is expected `O(n)` for `n ≥ 1`; its constant is uniform over
inputs and oracle choices. Empty grounds are covered by the dimension-zero clause.

The input list enumerates the ground set without repetitions. Extended nonnegative
expectation requires no measurability or integrability hypothesis.

Source: S. Har-Peled, *Geometric Approximation Algorithms*, revised online
[Chapter 22](https://sarielhp.org/book/chapters/lp.pdf), §22.6.2.1, Figure 22.5,
Lemma 22.6.8 and Theorem 22.6.9. -/
theorem_wanted solveVS_correctness_and_expected_cost :
    ∃ C : ℝ≥0, 0 < C ∧ ∃ K : ℕ → ℕ → ℕ → ℝ≥0,
      ∀ (α : Type) [DecidableEq α] [Fintype α] (V : ViolatorSpace α)
        (test : Finset α → α → Bool)
        (basisOf : (X : Finset α) → X.card ≤ V.dimension * (V.dimension + 1) → Finset α)
        (H : List α)
        (htest : ∀ B f, test B f = true ↔ f ∈ V.violators B)
        (hbasis : ∀ X hX, V.IsBasis (basisOf X hX) X)
        (hnodup : H.Nodup) (hground : H.toFinset = Finset.univ),
        let δ := V.dimension
        let n := Fintype.card α
        let law := solveVS δ test basisOf (δ + 1) H ∅
        (∀ outcome ∈ law.support, ∃ r : Result α,
          outcome = some r ∧ V.IsBasis r.basis Finset.univ ∧
            r.depth ≤ δ ∧ r.largestBasisInput ≤ δ * (δ + 1)) ∧
        (δ = 0 →
          (∀ B X, V.IsBasis B X → B = ∅) ∧ V.violators ∅ = ∅ ∧
          law = PMF.pure (some
            { basis := ∅
              violationTests := n
              basisComputations := 1
              depth := 0
              largestBasisInput := 0 })) ∧
        (1 ≤ δ → 1 ≤ n →
          expectedCount law Result.violationTests ≤ (C : ℝ≥0∞) * (δ ^ (δ + 1) * n : ℕ) ∧
          expectedCount law Result.basisComputations ≤
            (C : ℝ≥0∞) * ENNReal.ofReal (1 + ((δ : ℝ) * Real.log n) ^ δ)) ∧
        (∀ testCost basisCost : ℕ, 1 ≤ n →
          expectedCount law (work testCost basisCost) ≤
            (K δ testCost basisCost : ℝ≥0∞) * (n : ℝ≥0∞))

end ViolatorSpace.Seidel
