/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.TreapExpectedDepthWanted

set_option autoImplicit false

@[expose] public section

open scoped ENNReal

universe u v

namespace Cslib.Algorithms.Lean.Treap

/-- **Expected height of a treap or random binary search tree is logarithmic.** There is one
real constant `C` such that, for every `n ≥ 1` and every strictly increasing family of `n` keys,
the expected height is at most `C * log (n + 1)` in both of the following models. The height of
a tree is the largest edge depth of the `n` keys, the root having depth zero.

* The treap model: independent measurable real priorities with a common atomless probability
  law, and a random valid min-heap treap containing exactly those keys with their priority ranks,
  with invariants and entries required almost everywhere, as in
  `key_tree_law_and_expected_depth`. Atomlessness expresses the continuous-distribution
  assumption.
* The random-insertion model: `BinarySearchTree.fromList` applied to a uniformly random
  rearrangement of the keys; the `TimeM` annotation records the height alone.

For the fixed universe levels of the key type and the probability space, the constant does not
depend on `n`, on the key type, on the keys, on the probability space or on the priority law.
Expectations are in `ℝ≥0∞`, the bound is embedded using `ENNReal.ofReal`,
and `log` is the natural logarithm.

Source: R. Seidel and C. R. Aragon, *Randomized Search Trees*, Algorithmica 16(4–5),
464–497 (1996), §4.1, Lemma 4.8 and the remark on the height right after its proof.
https://rtheunissen.github.io/bst/docs/references/1996_seidel_aragon.pdf
The source uses the opposite heap convention and counts a key among its own ancestors;
reversing a uniform priority order preserves its law, and the two depth conventions differ by
one. -/
theorem_wanted expected_height_le_log :
    ∃ C : ℝ,
      (∀ {κ : Type u} {Ω : Type v} [LinearOrder κ] [MeasurableSpace Ω]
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
        (∫⁻ ω, ((Finset.univ.sup (fun i : Fin n =>
            edgeDepth (keys i) (Tree.keyTree (trees ω))) : ℕ) : ℝ≥0∞) ∂μ) ≤
          ENNReal.ofReal (C * Real.log ((n : ℝ) + 1))) ∧
      (∀ {κ : Type u} [LinearOrder κ]
        (n : ℕ) (hn : 1 ≤ n) (keys : Fin n → κ) (hkeys : StrictMono keys),
        TimeM.expectedTime
            (fun xs => ({ ret := (), time := Finset.univ.sup (fun i : Fin n =>
                edgeDepth (keys i) (BinarySearchTree.fromList xs)) } : TimeM ℕ Unit))
            (TimeM.uniformPermutation (List.ofFn keys)) ≤
          ENNReal.ofReal (C * Real.log ((n : ℝ) + 1)))

end Cslib.Algorithms.Lean.Treap
