/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Data.Finset.Lattice.Fold
public import Domains.Biology.Epidemiology.IBDPseudolikelihood

@[expose] public section

namespace WantedExt.Biology.IBDPseudolikelihoodWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators

/-- The measure represented by `longestComponent`, with genuine endpoint atoms at $0$ and $1$. -/
noncomputable def longestLaw {C : ℕ} (fit : FittingRules)
    (samples : List (IBDFeatures C)) (i : Fin C) : Measure ℝ :=
  ENNReal.ofReal (endpointMass samples i 0) • Measure.dirac 0 +
    ENNReal.ofReal (endpointMass samples i 1) • Measure.dirac 1 +
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity (fun x =>
      ENNReal.ofReal ((interiorSamples samples i).length / (samples.length : ℝ) *
        interiorKDE fit (interiorSamples samples i) x))

end WantedExt.Biology.IBDPseudolikelihoodWanted
