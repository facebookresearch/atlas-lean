/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import MathlibExt.Probability.ConvexOrder

@[expose] public section

open MeasureTheory MathlibExt.Probability.ConvexOrder
open scoped ENNReal

namespace WantedExt.Probability.ConvexOrder

/-- The convex order on `𝒫₁(ℝ)`: `μ` is smaller than `ν`, written `μ ≼_C ν`, when for
every convex `φ : ℝ → ℝ` the negative-part integrals `∫ φ⁻ dμ` and `∫ φ⁻ dν` are
finite — so both extended-real integrals are defined in `(-∞, ∞]` — and
`∫ φ dμ ≤ ∫ φ dν`. Convex functions on `ℝ` are automatically continuous hence Borel
measurable, so no measurability hypothesis is needed. Finite first moment is
`Integrable` of the identity; Borel is via `ℝ`'s standard Borel measurable-space
structure.

Sources: M. Beiglböck and N. Juillet, "On a problem of optimal transport under
marginal martingale constraints", _The Annals of Probability_ 44(1):42–106, 2016,
https://doi.org/10.1214/14-AOP966: Definition 2.1 (stated for finite measures with
finite first moment). -/
public def_wanted convexOrder :
    { R : P1 → P1 → Prop //
      ∀ μ ν : P1,
        R μ ν ↔
          ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
            (∫⁻ x, ENNReal.ofReal (-φ x) ∂(μ.1 : Measure ℝ) ≠ ⊤) ∧
              (∫⁻ x, ENNReal.ofReal (-φ x) ∂(ν.1 : Measure ℝ) ≠ ⊤) ∧
              erealIntegral (μ.1 : Measure ℝ) φ ≤ erealIntegral (ν.1 : Measure ℝ) φ }

end WantedExt.Probability.ConvexOrder
