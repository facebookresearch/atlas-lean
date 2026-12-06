/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Order.Partition.Finpartition
public import PhyslibExt.Chemistry.FiniteEnsembles

@[expose] public section

namespace WantedExt.Biology.CodonUsageEntropyDeficitWanted

open Finset Real MeasureTheory
open Chemistry.FiniteEnsembles (shannonEntropy)

/-- The number of fine partition atoms contained in `A`. -/
def atomCount {I : Type*} [DecidableEq I] {s : Finset I}
    (β : Finpartition s) (A : Finset I) : ℕ :=
  #{B : β.parts | B.1 ⊆ A}

/-- Uniform usage within each coarse atom; refinement makes the containing atom unique. -/
noncomputable def uniformExtension {I : Type*} [DecidableEq I] {s : Finset I}
    (α β : Finpartition s) (q : α.parts → ℝ) (B : β.parts) : ℝ :=
  ∑ A : α.parts with B.1 ⊆ A.1, q A / atomCount β A

/-- The entropy lost relative to uniform synonymous usage, in nats. -/
noncomputable def entropyDeficit {I : Type*} [DecidableEq I] {s : Finset I}
    (α β : Finpartition s) (q : α.parts → ℝ) (r : β.parts → ℝ) : ℝ :=
  shannonEntropy (uniformExtension α β q) - shannonEntropy r

/-- For a finite set of codons, `α` groups codons by amino acid and `β < α` is a strict
refinement (finer partitions are smaller in Mathlib). The positive amino-acid distribution
`q` is normalized by `hq1`; an extension has nonnegative weights summing to `q A` within
each amino acid. Zero codon weights are allowed, with `0 * log 0 = 0`.

The uniform extension assigns `q A / atomCount β A` to each class in `A`, maximizes Shannon
entropy, and has entropy `∑ A, q A * log (atomCount β A) + shannonEntropy q`. Conditional
entropy is the weighted entropy within amino acids. The deficit lies between zero and the
maximal conditional entropy; the endpoints characterize uniform usage and exactly one
positive class per amino acid, respectively.

The deficit equals `∑ B, r B * log (r B / uniformExtension α β q B)`, the Kullback–Leibler
divergence from uniform synonymous usage. Its nonnegativity is Gibbs' inequality
(`Chemistry.FiniteEnsembles.sum_mul_log_div_nonneg`). The equality with Mathlib's measure
divergence uses weighted Dirac measures and measurable singletons, and is stated in
`ENNReal`. The chi-squared divergence equals the homozygosity expression
`∑ A, q A * atomCount β A * ∑ B ⊆ A, (r B / q A) ^ 2 - 1` and bounds the deficit above.
The codon statistic `Δ` is the instance `β = ⊥`, the discrete partition.

Source: A. Hart and S. Martínez, "An entropy-based technique for classifying bacterial
chromosomes according to synonymous codon usage", arXiv:1510.04180 (2015), Section 2,
Proposition 1 and Section 2.1, https://doi.org/10.48550/arXiv.1510.04180. -/
public theorem_wanted entropyDeficit_eq_klDiv {I : Type*} [DecidableEq I] (s : Finset I)
    (α β : Finpartition s) (hβα : β < α) (q : α.parts → ℝ)
    (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1) :
    (∀ (A : α.parts) (B : β.parts), B.1 ⊆ A.1 →
      uniformExtension α β q B = q A / atomCount β A) ∧
    (∀ B, 0 < uniformExtension α β q B) ∧
    (∀ A, ∑ B with B.1 ⊆ A.1, uniformExtension α β q B = q A) ∧
    shannonEntropy (uniformExtension α β q) =
      ∑ A, q A * log (atomCount β A) + shannonEntropy q ∧
    ∀ r : β.parts → ℝ, (∀ B, 0 ≤ r B) → (∀ A, ∑ B with B.1 ⊆ A.1, r B = q A) →
      shannonEntropy r ≤ shannonEntropy (uniformExtension α β q) ∧
      shannonEntropy r - shannonEntropy q =
        -∑ A, q A * ∑ B with B.1 ⊆ A.1, r B / q A * log (r B / q A) ∧
      entropyDeficit α β q r =
        ∑ A, q A * log (atomCount β A) - (shannonEntropy r - shannonEntropy q) ∧
      0 ≤ entropyDeficit α β q r ∧
      entropyDeficit α β q r ≤ ∑ A, q A * log (atomCount β A) ∧
      (entropyDeficit α β q r = 0 ↔
        ∀ (A : α.parts) (B B' : β.parts), B.1 ⊆ A.1 → B'.1 ⊆ A.1 → r B = r B') ∧
      (entropyDeficit α β q r = ∑ A, q A * log (atomCount β A) ↔
        ∀ A : α.parts, ∃! B : β.parts, B.1 ⊆ A.1 ∧ 0 < r B) ∧
      entropyDeficit α β q r = ∑ B, r B * log (r B / uniformExtension α β q B) ∧
      (∀ [MeasurableSpace β.parts] [MeasurableSingletonClass β.parts],
        InformationTheory.klDiv (∑ B, ENNReal.ofReal (r B) • Measure.dirac B)
          (∑ B, ENNReal.ofReal (uniformExtension α β q B) • Measure.dirac B) =
            ENNReal.ofReal (entropyDeficit α β q r)) ∧
      ∑ B, uniformExtension α β q B * (r B / uniformExtension α β q B - 1) ^ 2 =
        ∑ A, q A * atomCount β A * ∑ B with B.1 ⊆ A.1, (r B / q A) ^ 2 - 1 ∧
      entropyDeficit α β q r ≤
        ∑ A, q A * atomCount β A * ∑ B with B.1 ⊆ A.1, (r B / q A) ^ 2 - 1

end WantedExt.Biology.CodonUsageEntropyDeficitWanted
