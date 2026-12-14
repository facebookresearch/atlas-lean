/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.OptimalTransport.SchrodingerBridge

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal unitInterval

namespace MathlibExt.MeasureTheory.SchrodingerBridgeWanted

open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings)
open MathlibExt.MeasureTheory.OptimalTransport.SchrodingerBridge

/-- **The static Schrödinger problem has a unique solution when its value is finite.**
Let `E` be a Polish space, `R` a probability measure on the paths `C(I, E)`, `R₀₁` its endpoint
law and `μ₀`, `μ₁` probability measures on `E`. If the value of the static Schrödinger problem
`staticValue μ₀ μ₁ R₀₁` is finite, then exactly one coupling of `μ₀` and `μ₁` minimizes
`klDiv · R₀₁`, and it is therefore the I-projection of `R₀₁` on the couplings.

Source: C. Léonard, “A survey of the Schrödinger problem and some of its connections with
optimal transport”, Discrete and Continuous Dynamical Systems 34(4):1533–1574 (2014),
https://doi.org/10.3934/dcds.2014.34.1533, §2.4, Proposition 1, p. 1540 (at most one solution)
and §2.5, Lemma 2.3, p. 1541 (a unique solution exactly when the value is finite, here with
`B = 0` since `R` is a probability measure); I. Csiszár, “I-divergence geometry of probability
distributions and minimization problems”, Annals of Probability 3(1):146–158 (1975),
https://doi.org/10.1214/aop/1176996454, (1.5), p. 147 (the I-projection). -/
public theorem_wanted existsUnique_isIProjection_of_staticValue_lt_top
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (R : Measure C(I, E)) [IsProbabilityMeasure R] (μ₀ μ₁ : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (h : staticValue μ₀ μ₁ (endpointLaw R) < ∞) :
    ∃! π, IsIProjection (Couplings μ₀ μ₁) (endpointLaw R) π

end MathlibExt.MeasureTheory.SchrodingerBridgeWanted
