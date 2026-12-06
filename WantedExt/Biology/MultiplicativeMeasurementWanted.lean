/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.Normalization
public import Domains.Biology.Omics.CompositionalCoherence

@[expose] public section

namespace WantedExt.Biology.MultiplicativeMeasurementWanted

open Finset MathlibExt.Biology.Omics.Normalization
  MathlibExt.Biology.Omics.CompositionalCoherence

/-- The deterministic observed composition for abundances `a` and efficiencies `b`. -/
noncomputable def observedComposition {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : PosComposition ι) : PosComposition ι :=
  closureOp ⟨a.1 * b.1, fun i => by
    simpa only [Pi.mul_apply] using mul_pos (a.2 i) (b.2 i)⟩

/-- For a nonempty finite collection of taxa, positive abundances `a` are measured with
positive taxon efficiencies `b`, fixed across samples, by closing their coordinatewise product.
Positive rescaling of all efficiencies leaves the observation unchanged. If `p = closureOp a`,
the observed-to-underlying proportion ratio is `b i / ∑ j, p j * b j`. This denominator can
vary across samples despite fixed efficiencies, as expressed by two positive samples on
`Fin 2` sharing one efficiency vector. These formulas describe deterministic expected
measurement distortion, not a distribution of finite sequencing read counts.

Source: M. R. McLaren, A. D. Willis and B. J. Callahan, "Consistent and correctable bias in
metagenomic sequencing experiments", eLife 8 (2019), e46923, Results, "A mathematical model of
MGS bias", equations (2)–(5), https://doi.org/10.7554/eLife.46923. -/
public theorem_wanted multiplicative_measurement {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : PosComposition ι) :
    (∀ i : ι,
      (observedComposition a b).1 i = a.1 i * b.1 i / ∑ j, a.1 j * b.1 j) ∧
    (∀ (t : ℝ) (ht : 0 < t),
      observedComposition a (b.smul t ht) = observedComposition a b) ∧
    (∀ i : ι,
      (observedComposition a b).1 i / (closureOp a).1 i =
        b.1 i / ∑ j, (closureOp a).1 j * b.1 j) ∧
    (∃ a₁ a₂ b₀ : PosComposition (Fin 2),
      (∑ j, (closureOp a₁).1 j * b₀.1 j) ≠
        ∑ j, (closureOp a₂).1 j * b₀.1 j)

end WantedExt.Biology.MultiplicativeMeasurementWanted
