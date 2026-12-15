/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDeriv
public import WantedExt.Analysis.BrennanIntegrabilityWanted

/-! # Brennan's conjecture on the open unit disk -/

@[expose] public section

namespace MathlibExt.Analysis.BrennanDiskIntegrabilityWanted

open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted (unitDisk)
open BrennanIntegrabilityWanted (DerivativeIntegrable)

/-- **Brennan's conjecture for univalent maps of the disk.** For every function
$f : \mathbb D \to \mathbb C$ that is holomorphic and injective on the open unit disk
$\mathbb D$, and every real $t$ with $-2 < t < 2/3$, the planar Lebesgue area integral

$$
\iint_{\mathbb D} |f'(z)|^t\,dA(z)
$$

is finite. The exponent is $t=2-q$ for $4/3<q<4$ in the inverse-map formulation.
The ambient extension of $f$ is unrestricted off the disk.

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping*
(§1.1, (1.13)–(1.14), p. 5)][bertilsson1999brennan]. -/
def conjecture : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f unitDisk → Set.InjOn f unitDisk →
    ∀ t ∈ Set.Ioo (-2 : ℝ) (2 / 3), DerivativeIntegrable unitDisk f t

/-- **Brennan's disk conjecture holds.** Every holomorphic injective map $f$ from the open
unit disk $\mathbb D$ to the complex plane has finite planar area integral of $|f'|^t$
over $\mathbb D$ for every real $t\in(-2,2/3)$. The cited thesis states this disk estimate
as a conjecture, without a proof for the full range.

Source: [D. Bertilsson, *On Brennan's conjecture in conformal mapping*
(§1.1, (1.13)–(1.14), p. 5)][bertilsson1999brennan]. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.BrennanDiskIntegrabilityWanted

namespace MathlibExt.Analysis.BrennanDiskIntegrabilityWanted.Tests

open MeasureTheory
open scoped ENNReal

-- Pin the source and target hypotheses, both open endpoints, the norm of the complex derivative,
-- and the actual planar volume on the open disk, independently of the imported definitions.
example : conjecture ↔
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → Set.InjOn f (Metric.ball 0 1) →
      ∀ t : ℝ, -2 < t ∧ t < 2 / 3 →
        (∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (Real.rpow ‖deriv f z‖ t) ∂volume) < ∞ :=
  Iff.rfl

end MathlibExt.Analysis.BrennanDiskIntegrabilityWanted.Tests
