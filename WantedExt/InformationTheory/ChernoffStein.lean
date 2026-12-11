/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.ChernoffStein

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace InformationTheory.SteinTesting

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Chernoff–Stein lemma.** For iid observations from fixed probability measures $P$ or $Q$,
fix any allowed false-alarm probability $0<\epsilon<1$. The supremum of achievable exponential
rates of decay of the probability of accepting $P$ under $Q$ equals $D(P\Vert Q)$ in nats.
Consequently the exponent as $\epsilon$ decreases to zero has the same value. Relative entropy
and the exponent take values in $[0,\infty]$; no domination, finite-alphabet or finite-divergence
hypothesis is imposed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §14.5, Definition 14.13 and Theorem 14.14, pp. 286–288. The theorem
states the exponent for every fixed tolerance strictly between zero and one and its limit at
zero, including infinite divergence. The general statement is a Lean proof target; the
non-dominated case is proved in this formalization.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem_wanted chernoff_stein_lemma (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, exponent P Q ε = klDiv P Q) ∧
      Tendsto (exponent P Q) (𝓝[>] (0 : ℝ)) (𝓝 (klDiv P Q))

end InformationTheory.SteinTesting
