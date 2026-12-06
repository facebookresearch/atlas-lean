/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

@[expose] public section

open Set
open Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

namespace WantedExt.Biology.DriftDivisionTumorWanted

/-- **Honest evolution and population control for the drift–division tumor model.**
Cells age at unit speed, divide at trait zero with symmetric daughter density `G`, and die
independently at constant rate `m`. For `b > 0`, `β ≥ 3`, assume
`G(x,y) ≤ b ((1+x)^(-(β+1)) (1+y)^(-β) + (1+x)^(-β) (1+y)^(-(β+1)))`
for nonnegative traits. Set `m₀ = (β-1)(b-β)/(2β-5)` if `b > β`, otherwise zero, and
`m₁ = max m₀ m_*`, where `m_*` is the extinction threshold of the marginal cycle law.

For `m > m₀` the generator is closable, and every initial probability density has a unique
positive classical Fokker–Planck solution preserving total probability. For `m > m₁`, each
such solution admits positive `α` and `σ` for which the finite weighted norm
`∫ |f(γ)| (1 + σ|γ| + ∑ x ∈ γ, exp(-αx)) dλ` does not increase; the expected population
is bounded by `σ⁻¹` times its initial weighted norm, uniformly on nonnegative times.

The source's domain condition is `D(A) = W ∩ E_m`: symmetric Sobolev representatives and a
finite first moment, packaged by `IsInitialDensity`. `DaughterDensity` includes joint
measurability, nonnegativity, symmetry, nonnegative support and mass one. Classical solutions
use the closed generator graph and a one-sided derivative at zero. As in the pinned model,
`α` and `σ` are chosen after the initial density and solution. The marginal has almost surely
positive cycle lengths; subcriticality requires `m > m_*`, whereas almost-sure lineage
extinction holds also at criticality, `m ≥ m_*`, by the Galton–Watson extinction criterion.

Source: Y. Kozitsky and K. Pilorz, "Modeling tumor growth: a simple individual-based model
and its analysis" (2020), Section 3.4, Theorem 3.3, formulas (3.21), (3.27)–(3.31), and
Section 3.6; <https://doi.org/10.48550/arXiv.2003.09342>. Published in
*Order, Disorder and Criticality*, vol. 6, pp. 201–221;
<https://doi.org/10.1142/9789811216220_0005>. -/
public theorem_wanted honest_wellPosed_and_populationBound (G : DaughterDensity) {b β : ℝ}
    (hb : 0 < b) (hβ : 3 ≤ β) (hG : G.DecayBound b β) {m : ℝ}
    (hm : honestyThreshold b β < m) :
    (∀ u v v' : StateSpace, (u, v) ∈ closure (generatorGraph G m) →
      (u, v') ∈ closure (generatorGraph G m) → v = v') ∧
    (∀ f₀ : StateSpace, IsInitialDensity m f₀ →
      ∃ f : ℝ → StateSpace, f 0 = f₀ ∧ IsClassicalSolution G m f ∧
        (∀ t : ℝ, 0 ≤ t → IsPositive (f t) ∧ ‖f t‖ = 1) ∧
        ∀ g : ℝ → StateSpace, g 0 = f₀ → IsClassicalSolution G m g →
          (∀ t : ℝ, 0 ≤ t → IsPositive (g t)) → ∀ t : ℝ, 0 ≤ t → g t = f t) ∧
    (stabilityThreshold G b β < m → ∀ f₀ : StateSpace, IsInitialDensity m f₀ →
      ∀ f : ℝ → StateSpace, f 0 = f₀ → IsClassicalSolution G m f →
        (∀ t : ℝ, 0 ≤ t → IsPositive (f t)) →
        ∃ α : ℝ, 0 < α ∧ ∃ σ : ℝ, 0 < σ ∧ weightedNorm σ α f₀ < ⊤ ∧
          (∀ t : ℝ, 0 < t → weightedNorm σ α (f t) ≤ weightedNorm σ α f₀) ∧
          (∀ t : ℝ, 0 ≤ t → expectedSize (f t) ≤
            (ENNReal.ofReal σ)⁻¹ * weightedNorm σ α f₀))

end WantedExt.Biology.DriftDivisionTumorWanted
