/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.SevastyanovLongestEdges
public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Extreme branches of a Sevast'yanov tree

The two point processes are characterized by their joint Laplace functional. The independent
Poisson factors are inside the expectation over the common martingale limit, not outside it.
For the point-process statement we make explicit the non-lattice hypothesis of the renewal
result used in the proof. The shift condition at exponent zero alone does not imply it.
-/

@[expose] public section

open AgeDependentBranching MeasureTheory Filter Set
open scoped Topology NNReal

namespace SevastyanovTree

/-- Start from one ancestor with i.i.d. positive finite lifetime–offspring marks of law `ν`.
Assume finite mean offspring strictly above one, positive `α` solving `E[L exp(-αT)] = 1`,
integrable `exp(-αT)L log₊ L`, and strictly positive lifetime tail with shift ratios tending
to `exp(-βa)` for all `a ≥ 0`, `β ≥ 0`. Almost surely on survival, the longest pendant length
per unit time tends to `α/(α+β)`; the same holds for interior lengths if `β > 0`.
Survival means there is a living individual at every nonnegative time; empty maxima are `−∞`.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, Theorem 1.1 and (1.1)–(1.8). -/
theorem_wanted longest_growth_on_survival (ν : Measure LifeMark) [IsProbabilityMeasure ν]
    {α β : ℝ} (hmean : Integrable (fun p : LifeMark ↦ (p.2 : ℝ)) ν)
    (hsuper : 1 < ∫ p : LifeMark, (p.2 : ℝ) ∂ν) (hα : 0 < α)
    (hroot : reproductionTransform ν α = 1)
    (hlog : Integrable (fun p : LifeMark ↦ Real.exp (-α * p.1.1) * p.2 *
      max 0 (Real.log p.2)) ν) (htail : HasShiftExponent (lifetimeTail ν) β) :
    ∀ᵐ ω ∂treeLaw ν, survives ω →
      Tendsto (fun t : ℝ ↦ longest ω t .pendant * (↑t⁻¹ : EReal)) atTop
        (𝓝 (↑(α / (α + β)) : EReal)) ∧
      (0 < β → Tendsto (fun t : ℝ ↦ longest ω t .interior * (↑t⁻¹ : EReal)) atTop
        (𝓝 (↑(α / (α + β)) : EReal)))

/-- Start from one ancestor with i.i.d. marks of law `ν` (positive finite lifetime `T`, natural
child count `L`). Assume integrable `L` with mean above one, `α > 0` with `E[L exp(-αT)] = 1`,
integrable `exp(-αT)L log₊ L`, non-lattice lifetime, and positive survival tail with exponent
`β ≥ 0` and shift ratios `exp(-βa)` for every `a ≥ 0`. Write `c = 1/E[αT exp(-αT)L]`,
`d = α+β` and center at the characteristic length. There is a measurable nonnegative limit
`Z` of the coming-generation martingale `∑_{alive} Lᵤ exp(-αdᵤ)`, positive exactly on survival
a.s. The joint Laplace functional of the two centered clouds converges, on nonnegative
continuous compactly supported tests `f,g`, to that of independent Poisson processes given
`Z`, with densities `cZα exp(-dx)` and `cZβ exp(-dx)`, respectively. For any real thresholds
`x,y`, the joint centered maxima distribution tends to the mixed joint void probability
`E[exp(-cZ(α exp(-dx)+β exp(-dy))/d)]`, including the `−∞` empty-maximum convention.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.4), (1.7), Theorem 1.2,
Proposition 2.4, Lemma 2.5 and Fact 2.6. The non-lattice condition in Fact 2.6 is explicit here;
the displayed distribution function is the Poisson void-probability form of Theorem 1.2. -/
theorem_wanted centered_edges_poisson_limit (ν : Measure LifeMark) [IsProbabilityMeasure ν]
    {α β : ℝ} (hmean : Integrable (fun p : LifeMark ↦ (p.2 : ℝ)) ν)
    (hsuper : 1 < ∫ p : LifeMark, (p.2 : ℝ) ∂ν) (hα : 0 < α)
    (hroot : reproductionTransform ν α = 1)
    (hlog : Integrable (fun p : LifeMark ↦ Real.exp (-α * p.1.1) * p.2 *
      max 0 (Real.log p.2)) ν) (htail : HasShiftExponent (lifetimeTail ν) β)
    (hnonlattice : ∀ a : ℝ, 0 < a → ν {p | ∃ k : ℕ, p.1.1 = a * k} < 1) :
    let P := treeLaw ν
    let c := intensityFactor ν α
    let d := α + β
    let ℓ := characteristicLength (lifetimeTail ν) α
    ∃ Z : Marks → ℝ≥0, Measurable Z ∧
      (∀ᵐ ω ∂P, Tendsto (martingaleValue ω α) atTop (𝓝 (Z ω : ℝ)) ∧
        (0 < Z ω ↔ survives ω)) ∧
      (∀ f g : ℝ → ℝ, Continuous f → Continuous g → HasCompactSupport f → HasCompactSupport g →
        (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
        Tendsto (fun t ↦ ∫ ω, Real.exp (-(∫ x, f x ∂centeredCloud ω t (ℓ t) .pendant) -
          ∫ x, g x ∂centeredCloud ω t (ℓ t) .interior) ∂P) atTop
          (𝓝 (∫ ω, Real.exp (-c * Z ω * ∫ x : ℝ,
            (α * (1 - Real.exp (-f x)) + β * (1 - Real.exp (-g x))) * Real.exp (-d * x)) ∂P))) ∧
      (∀ x y : ℝ, Tendsto (fun t ↦ P.real {ω | longest ω t .pendant ≤ ↑(ℓ t + x) ∧
          longest ω t .interior ≤ ↑(ℓ t + y)}) atTop
        (𝓝 (∫ ω, Real.exp (-c * Z ω * (α * Real.exp (-d * x) + β * Real.exp (-d * y)) / d) ∂P)))

/-- For the tree started from one ancestor, assume positive finite lifetimes with non-lattice
law, finite mean offspring above one, `α > 0` solving the discounted offspring equation,
integrable `exp(-αT)L log₊ L`, and a positive lifetime tail with shift exponent `β ≥ 0`.
Given survival, the probability the longest pendant edge strictly exceeds the longest
interior edge tends to `α/(α+β)`. The conditioning matters: a finite extinct tree eventually
has no pendant edge. A tie is not counted as a pendant win.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, Theorem 1.2 and Remark 1.4;
conditional-on-survival version of the Poisson marking observation. -/
theorem_wanted pendant_wins_on_survival (ν : Measure LifeMark) [IsProbabilityMeasure ν]
    {α β : ℝ} (hmean : Integrable (fun p : LifeMark ↦ (p.2 : ℝ)) ν)
    (hsuper : 1 < ∫ p : LifeMark, (p.2 : ℝ) ∂ν) (hα : 0 < α)
    (hroot : reproductionTransform ν α = 1)
    (hlog : Integrable (fun p : LifeMark ↦ Real.exp (-α * p.1.1) * p.2 *
      max 0 (Real.log p.2)) ν) (htail : HasShiftExponent (lifetimeTail ν) β)
    (hnonlattice : ∀ a : ℝ, 0 < a → ν {p | ∃ k : ℕ, p.1.1 = a * k} < 1) :
    let P := treeLaw ν
    Tendsto (fun t ↦ P.real {ω | survives ω ∧ longest ω t .interior < longest ω t .pendant} /
      P.real {ω | survives ω}) atTop (𝓝 (α / (α + β)))

end SevastyanovTree
