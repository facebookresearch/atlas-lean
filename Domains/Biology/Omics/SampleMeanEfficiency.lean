/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.MultiplicativeMeasurement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Sample dependence in multiplicative measurement of a community composition

For a positive community abundance vector `a` and a fixed positive protocol efficiency vector
`b`, `expectedComposition a b` is the closure of their coordinatewise product. The imported
model gives its coordinate formula, invariance under positive rescaling of `b`, and the ratio
of an observed proportion to the corresponding underlying proportion. This is a deterministic
model of measurement distortion, not a law for finite read counts.

The denominator of that ratio is the sample's `meanEfficiency`. Two samples can give different
denominators for the same protocol exactly when some pair of taxa has different efficiencies.
The proof compares two communities, each with one taxon's abundance doubled.

Source for the model: M. R. McLaren, A. D. Willis and B. J. Callahan, “Consistent and
correctable bias in metagenomic sequencing experiments,” *eLife* 8 (2019), e46923,
“A mathematical model of MGS bias,” equations (2)–(5).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Omics.SampleMeanEfficiency

open MathlibExt.Biology.Omics.Normalization MathlibExt.Biology.Omics.CompositionalCoherence
open Domains.Biology.Omics.MultiplicativeMeasurement

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For a nonempty finite set of taxa with positive sample abundances `a` and positive protocol
efficiencies `b`, the mean efficiency is the sum of the efficiencies weighted by the underlying
proportions (the closure of `a`). Source: McLaren, Willis and Callahan (2019), “A mathematical
model of MGS bias,” equations (2)–(5), for the model and its mean efficiency. -/
noncomputable def meanEfficiency (a b : PosComposition ι) : ℝ :=
  ∑ j, (closureOp a).1 j * b.1 j

/-- On a nonempty finite set of taxa, fix positive protocol efficiencies $b_j$ and a taxon $i$, and
take two samples with positive abundances $a_j$ and $a'_j$. In a sample with abundances $a_j$, the
observed proportion of taxon $i$ is $a_i b_i / \sum_j a_j b_j$, its underlying proportion is
$a_i / \sum_j a_j$, and the sample's mean efficiency is the sum of the efficiencies weighted by the
underlying proportions. Taxon $i$ has the same ratio of observed to underlying proportion in the two
samples exactly when the two samples have the same mean efficiency. Derived here from the
proportion-error formula of McLaren, Willis and Callahan (2019), “A mathematical model of MGS bias,”
equations (2)–(5). -/
theorem proportionError_eq_iff_meanEfficiency_eq (a a' b : PosComposition ι) (i : ι) :
    (expectedComposition a b).1 i / (closureOp a).1 i =
      (expectedComposition a' b).1 i / (closureOp a').1 i ↔
      meanEfficiency a b = meanEfficiency a' b := by
  rw [expectedComposition_div_underlying, expectedComposition_div_underlying]
  change b.1 i / meanEfficiency a b = b.1 i / meanEfficiency a' b ↔ _
  simp only [div_eq_mul_inv]
  constructor
  · exact fun h => inv_injective (mul_left_cancel₀ (b.2 i).ne' h)
  · intro h
    rw [h]

private noncomputable def enrichedSample (i : ι) : PosComposition ι := by
  classical
  exact ⟨fun j => 1 + if i = j then 1 else 0,
    fun j => by by_cases h : i = j <;> simp [h]⟩

private theorem meanEfficiency_enrichedSample (b : PosComposition ι) (i : ι) :
    meanEfficiency (enrichedSample i) b =
      ((∑ j, b.1 j) + b.1 i) / ((Fintype.card ι : ℝ) + 1) := by
  classical
  have htotal : ∑ j, (enrichedSample i).1 j = (Fintype.card ι : ℝ) + 1 := by
    simp [enrichedSample, Finset.sum_add_distrib]
  simp only [meanEfficiency, closureOp, div_mul_eq_mul_div, ← Finset.sum_div, htotal]
  congr 1
  simp [enrichedSample, add_mul, ite_mul, Finset.sum_add_distrib]

/-- For fixed positive protocol efficiencies $b_j$ on a nonempty finite set of taxa, the mean
efficiency of a sample with positive abundances $a_j$ is $\sum_j p_j b_j$, where
$p_j = a_j / \sum_k a_k$ are its underlying proportions. There exist two samples with positive
abundances whose mean efficiencies differ if and only if two taxa have different efficiencies. This
criterion is derived here from the multiplicative model of McLaren, Willis and Callahan (2019), “A
mathematical model of MGS bias,” equations (2)–(5). -/
theorem exists_meanEfficiency_ne_iff (b : PosComposition ι) :
    (∃ a a' : PosComposition ι, meanEfficiency a b ≠ meanEfficiency a' b) ↔
      ∃ i j : ι, b.1 i ≠ b.1 j := by
  constructor
  · rintro ⟨a, a', h⟩
    by_contra! hconst
    obtain ⟨i⟩ := ‹Nonempty ι›
    have havg (s : PosComposition ι) : meanEfficiency s b = b.1 i := by
      calc
        meanEfficiency s b = ∑ j, (closureOp s).1 j * b.1 i :=
          Finset.sum_congr rfl fun j _ => congrArg _ (hconst j i)
        _ = b.1 i := by rw [← Finset.sum_mul, sum_closureOp, one_mul]
    exact h ((havg a).trans (havg a').symm)
  · rintro ⟨i, j, hij⟩
    refine ⟨enrichedSample i, enrichedSample j, ?_⟩
    rw [meanEfficiency_enrichedSample, meanEfficiency_enrichedSample]
    have hden : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
    exact fun heq => hij (add_left_cancel ((div_left_inj₀ hden).mp heq))

end Domains.Biology.Omics.SampleMeanEfficiency
