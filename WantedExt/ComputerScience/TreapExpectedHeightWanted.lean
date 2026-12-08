/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.Treap
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import WantedExt.ComputerScience.TreapExpectedDepthWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.Independence.Basic

set_option autoImplicit false

@[expose] public section

open scoped ENNReal

namespace Cslib.Algorithms.Lean.Treap

/-- Height of a key tree over the given keys: the maximum edge depth of any of
the keys, measured in edges from the root. For no keys this maximum is zero. -/
def height {κ : Type*} [LinearOrder κ] {n : ℕ} (keys : Fin n → κ)
    (tree : BinaryTree κ) : ℕ :=
  Finset.univ.sup (fun i => edgeDepth (keys i) tree)

/-- **Expected height of a treap or random binary search tree.** For strictly
increasing keys and independent measurable real priorities with a common
atomless probability law, the expected height of the resulting treap — and of
the binary search tree built by insertion in uniformly random order — is
`O(log (n + 1))`, where height is the maximum key depth in edges from the root.
The constant is absolute: one `c ≥ 0` works for every key type, every `n ≥ 1`,
every strictly increasing key vector, and every common continuous priority
distribution. Expectations are in `ℝ≥0∞`; the real bound is embedded using
`ENNReal.ofReal`. The logarithm base is absorbed into `c`, so `Real.log` is
used. The `TimeM` annotation records height alone.

Source: R. Seidel and C. R. Aragon, *Randomized Search Trees*, Algorithmica
16(4–5), 464–497 (1996), §4.1, Lemma 4.8 and the height discussion immediately
following its proof.
https://rtheunissen.github.io/bst/docs/references/1996_seidel_aragon.pdf -/
theorem_wanted expected_height_isBigO_log :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {κ Ω : Type*} [LinearOrder κ] [MeasurableSpace Ω]
    (n : ℕ) (hn : 1 ≤ n) (keys : Fin n → κ) (hkeys : StrictMono keys)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NoAtoms ν]
    (priorities : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ)
    (trees : Ω → Tree κ Unit)
    (hValid : ∀ᵐ ω ∂μ, Tree.Valid (trees ω))
    (hEntries : ∀ᵐ ω ∂μ, ∀ (key : κ) (priority : ℕ),
      Tree.MemNode key () priority (trees ω) ↔
        ∃ i : Fin n, key = keys i ∧
          priority = priorityRank (fun j => priorities j ω) i),
    (∫⁻ ω, (height keys (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (c * Real.log ((n : ℝ) + 1)) ∧
    TimeM.expectedTime
      (fun xs => ({ ret := (), time := height keys (BinarySearchTree.fromList xs) }
        : TimeM ℕ Unit))
      (TimeM.uniformPermutation (List.ofFn keys)) ≤
      ENNReal.ofReal (c * Real.log ((n : ℝ) + 1))

end Cslib.Algorithms.Lean.Treap
