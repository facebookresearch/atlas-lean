/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.MeasureTheory.OptimalTransport.MongeKantorovich
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings kantorovichCost)

namespace WantedExt.MeasureTheory.EntropicOptimalTransportWanted

/-- **Entropically regularized optimal transport cost.** Let $X$ and $Y$ be Polish spaces carrying
Borel probability measures $\mu$ and $\nu$, let $c : X \times Y \to [0, \infty)$ be measurable, and
let $\varepsilon > 0$. Then
$\mathrm{OT}_\varepsilon(\mu, \nu) := \inf_{\pi \in \Pi(\mu, \nu)} \{\int c \, d\pi + \varepsilon
D(\pi \,\|\, \mu \otimes \nu)\} \in [0, \infty]$,
where $\Pi(\mu, \nu)$ is `Couplings μ ν` and $D$ is `InformationTheory.klDiv`.
Sources: M. Cuturi, Sinkhorn distances: lightspeed computation of optimal transport,
Adv. Neural Inf. Process. Syst. 26 (2013), 2292–2300;
G. Peyré and M. Cuturi, Computational Optimal Transport: With Applications to Data Science,
Found. Trends Mach. Learn. 11(5–6) (2019), 355–607, Section 4.1. -/
def_wanted entropicTransportCost {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : X × Y → ℝ≥0) (hc : Measurable c)
    (ε : ℝ) (hε : 0 < ε) :
    {x : ℝ≥0∞ // x = ⨅ π ∈ Couplings μ ν,
      (kantorovichCost (fun p => ↑(c p)) π +
        ENNReal.ofReal ε * InformationTheory.klDiv π (μ.prod ν))}

end WantedExt.MeasureTheory.EntropicOptimalTransportWanted
