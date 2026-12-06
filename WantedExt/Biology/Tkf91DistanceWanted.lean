/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BerryEsseen
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Order.Interval.Set.ProjIcc

@[expose] public section

namespace WantedExt.Biology.Tkf91DistanceWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The TKF91 branching parameter. For `0 < lam < μ` and `t ≥ 0`, a mortal
link has no descendants at time `t` with probability `μ * tkfBeta lam μ t`.
Source: Thorne, Kishino and Felsenstein (1991), equations (8)–(10). -/
noncomputable def tkfBeta (lam μ t : ℝ) : ℝ :=
  (1 - Real.exp (-(μ - lam) * t)) / (μ - lam * Real.exp (-(μ - lam) * t))

/-- Descendants of one mortal link, including itself if it survives, in the
linear birth–death process with birth rate `lam` and death rate `μ` per link.
For `0 < lam < μ` and `t ≥ 0`, the mass at zero is `μ * tkfBeta lam μ t`;
conditional on a positive count, the count is one plus a geometric random count
with success probability `1 - lam * tkfBeta lam μ t`. The interval projection
only totalizes the formula outside this parameter domain. -/
noncomputable def mortalDescendantLaw (lam μ t : ℝ) : Measure ℕ :=
  let β := tkfBeta lam μ t
  ENNReal.ofReal (μ * β) • Measure.dirac 0 +
    ENNReal.ofReal (1 - μ * β) •
      Measure.map Nat.succ
        (geometricMeasure (Set.projIcc 0 1 zero_le_one (1 - lam * β)))

/-- TKF91 length at time `t`, conditional on root length `M`. For
`0 < lam < μ` and `t ≥ 0`, sum the independent descendants of the `M` mortal
links and the geometric count descended from the immortal link. This is
birth–death with immigration: rates `lam * (M + 1)` and `μ * M` from state `M`.
Substitutions and alphabet states do not affect this length law. -/
noncomputable def lengthTransition (lam μ t : ℝ) (M : ℕ) : Measure ℕ :=
  Measure.map (fun x : ℕ × (Fin M → ℕ) => x.1 + ∑ i, x.2 i)
    ((geometricMeasure
      (Set.projIcc 0 1 zero_le_one (1 - lam * tkfBeta lam μ t))).prod
      (Measure.pi fun _ : Fin M => mortalDescendantLaw lam μ t))

/-- Joint leaf-length law of a cherry of height `h`. For `0 < lam < μ`
and `h ≥ 0`, the root has stationary mass `(1 - lam / μ) * (lam / μ)^M`
and mean `lam / (μ - lam)`. Both branches start from that same root length
and evolve independently conditional on it. The leaf-to-leaf distance is `2 * h`.
The interval projection totalizes the root parameter outside the stated domain. -/
noncomputable def cherryLengthLaw (lam μ h : ℝ) : Measure (ℕ × ℕ) :=
  Measure.sum fun M : ℕ =>
    (geometricMeasure (Set.projIcc 0 1 zero_le_one (1 - lam / μ)) {M}) •
      (lengthTransition lam μ h M).prod (lengthTransition lam μ h M)

/-- Probability that the length-only estimator `f` returns the true height,
averaged over the height prior. The conditional observation law is
`cherryLengthLaw lam μ h`. Every function on `ℕ × ℕ` is measurable. -/
noncomputable def lengthEstimationSuccess (lam μ : ℝ) (prior : Measure ℝ)
    (f : ℕ × ℕ → ℝ) : ℝ :=
  ∫ h : ℝ, (cherryLengthLaw lam μ h).real {y | f y = h} ∂prior

/-- **Impossibility of consistent distance estimation from TKF91 sequence lengths.**
For every fixed deletion rate `μ > 0` and two cherry heights `h₁ > h₂ > 0`,
the limsup of the total variation distance between their stationary joint
leaf-length laws, as `lam` approaches `μ` through `0 < lam < μ`, is strictly below one.
Total variation uses the source's normalization: half the sum of the absolute
differences of real singleton masses.

For every probability prior concentrated on positive heights and assigning
positive mass to two distinct heights, the limsup of the optimal length-only
estimator's success probability is also strictly below one. The prior may have
additional atoms or a nonatomic part. The supremum over all `f : ℕ × ℕ → ℝ`
is inside the limsup, so the estimator may depend on `lam`. Success is averaged
over the prior using the conditional law `cherryLengthLaw lam μ h`.
Since pairwise distance is `2 * h`, this also obstructs exact distance estimation
as the stationary expected length `lam / (μ - lam)` tends to infinity.
The Berry–Esseen prerequisite is
`MathlibExt.Probability.BerryEsseenWanted.berry_esseen`.

Source: Wai-Tong Louis Fan, Brandon Legried and Sebastien Roch,
"Impossibility of consistent distance estimation from sequence lengths under the
TKF91 model", arXiv:2005.11625 (2020), Definitions 1–2, Theorem 1 and Remark 1,
https://doi.org/10.48550/arXiv.2005.11625.
The branch laws use J. L. Thorne, H. Kishino and J. Felsenstein,
"An evolutionary model for maximum likelihood alignment of DNA sequences",
Journal of Molecular Evolution 33 (1991), 114–124, equations (8)–(10). -/
theorem_wanted tkf91_length_distance_impossibility (μ h₁ h₂ : ℝ)
    (hμ : 0 < μ) (hh₂ : 0 < h₂) (hh₁₂ : h₂ < h₁) :
    (Filter.limsup
      (fun lam : ℝ =>
        (1 / 2 : ℝ) * ∑' y : ℕ × ℕ,
          |(cherryLengthLaw lam μ h₁).real {y} -
            (cherryLengthLaw lam μ h₂).real {y}|)
      (nhdsWithin μ (Set.Ioo 0 μ)) < 1) ∧
    (∀ (prior : Measure ℝ), IsProbabilityMeasure prior →
      prior (Set.Ioi 0)ᶜ = 0 →
      ∀ (a b : ℝ), a ≠ b → 0 < prior {a} → 0 < prior {b} →
        Filter.limsup
          (fun lam : ℝ => ⨆ f : ℕ × ℕ → ℝ, lengthEstimationSuccess lam μ prior f)
          (nhdsWithin μ (Set.Ioo 0 μ)) < 1)

end WantedExt.Biology.Tkf91DistanceWanted
