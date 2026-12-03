/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CompositionalCoherence
import Mathlib.Algebra.BigOperators.Field

/-!
# Multiplicative measurement of a community composition

For positive abundance and efficiency vectors, the expected composition is the closure of their
coordinatewise product. Here “expected” refers to a deterministic proportion, not a random count.

Reference: M. R. McLaren, A. D. Willis and B. J. Callahan, “Consistent and correctable bias in
metagenomic sequencing experiments,” *eLife* 8 (2019), e46923, equations (2)–(5).
- DOI: https://doi.org/10.7554/eLife.46923
-/

@[expose] public section

namespace Domains.Biology.Omics.MultiplicativeMeasurement

open MathlibExt.Biology.Omics.Normalization MathlibExt.Biology.Omics.CompositionalCoherence

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The expected composition for abundances `a` and fixed efficiencies `b`: each coordinate
`aᵢ bᵢ` is divided by the sum of these products over all parts. -/
noncomputable def expectedComposition (a b : PosComposition ι) : PosComposition ι :=
  closureOp ⟨fun i => a.1 i * b.1 i, fun i => mul_pos (a.2 i) (b.2 i)⟩

/-- The observed fraction of part `i` is its efficiency-weighted abundance divided by the
sample's total efficiency-weighted abundance. -/
theorem expectedComposition_apply (a b : PosComposition ι) (i : ι) :
    (expectedComposition a b).1 i = a.1 i * b.1 i / ∑ j, a.1 j * b.1 j := rfl

/-- Multiplying every efficiency by the same positive constant leaves the whole observed
composition unchanged. -/
theorem expectedComposition_smul_efficiency (a b : PosComposition ι) (c : ℝ) (hc : 0 < c) :
    expectedComposition a (b.smul c hc) = expectedComposition a b := by
  apply Subtype.ext
  funext i
  simp only [expectedComposition_apply, PosComposition.smul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ c, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']

/-- The observed proportion divided by the underlying proportion is the part's efficiency
relative to the sample mean efficiency, weighted by the underlying proportions. -/
theorem expectedComposition_div_underlying (a b : PosComposition ι) (i : ι) :
    (expectedComposition a b).1 i / (closureOp a).1 i =
      b.1 i / ∑ j, (closureOp a).1 j * b.1 j := by
  rw [expectedComposition_apply]
  simp only [closureOp, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_div_div_eq, div_div_eq_mul_div, mul_assoc, mul_comm (∑ j, a.1 j * b.1 j),
    mul_div_mul_left _ _ (a.2 i).ne']

end Domains.Biology.Omics.MultiplicativeMeasurement
