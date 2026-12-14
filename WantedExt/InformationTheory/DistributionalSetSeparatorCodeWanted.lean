/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.SetSeparatorCode
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Distributional prefix-free set-separator codes of linear expected length -/

@[expose] public section

namespace WantedExt.InformationTheory.DistributionalSetSeparatorCodeWanted

open MathlibExt.InformationTheory

/-- **Distributional prefix-free set-separator codes of linear expected length.** For a finite
universe `U` and any distribution `μ` over disjoint pairs `(A, B)` of subsets of `U`, there is a
prefix-free set-separator code on `U`, depending on `μ`, whose expected encoded length is at
most twice the expected total size of the pair plus seven:

`E_{(A,B) ~ μ} |enc (A, B)| ≤ 2 E_{(A,B) ~ μ} (|A| + |B|) + 7`.

Each expectation is written as the sum over the pairs of the probability `μ` gives a pair times
the quantity at it, a finite sum since `U` is finite. The code is a
`MathlibExt.InformationTheory.SetSeparatorCode`, so it is deterministic and separates every
disjoint pair, whatever its probability under `μ`, and `SetSeparatorCode.IsPrefixFree` is
prefix-freeness of the set of words it emits. Only the expected length depends on `μ`.

Source: Tianxiao Li, Jingxun Liang, Huacheng Yu and Renfei Zhou, "Tight Cell-Probe Lower Bounds
for Dynamic Succinct Dictionaries", 64th IEEE Symposium on Foundations of Computer Science
(FOCS), 2023, the "Inner Game" separator encoding (Theorem 5.2 of the full version); Bernard
Chazelle, Joe Kilian, Ronitt Rubinfeld and Ayellet Tal, "The Bloomier Filter: An Efficient Data
Structure for Static Support Lookup Tables", Proceedings of the 15th ACM-SIAM Symposium on
Discrete Algorithms (SODA), 2004, §2, for the two-set lookup problem. Prefix-freeness of the
emitted words is the convention of this repository's set-separator code, as
`MathlibExt.InformationTheory.SetSeparatorCode` records. -/
public theorem_wanted exists_isPrefixFree_expected_length_le {U : Type*} [Fintype U]
    [DecidableEq U] (μ : PMF {p : Finset U × Finset U // Disjoint p.1 p.2}) :
    ∃ code : SetSeparatorCode U, code.IsPrefixFree ∧
      ∑ p, (μ p).toReal * ((code.enc p).length : ℝ) ≤
        2 * ∑ p, (μ p).toReal * ((p.val.1.card + p.val.2.card : ℕ) : ℝ) + 7

end WantedExt.InformationTheory.DistributionalSetSeparatorCodeWanted
