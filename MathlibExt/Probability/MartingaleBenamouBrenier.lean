/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ItoDensity
public import MathlibExt.Probability.ItoIntegralProperties
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.Convex.Continuous

/-!
# The martingale Benamou–Brenier problem and stretched Brownian motion

For probability measures `μ`, `ν` on `ℝᵈ` with finite second moments in convex order, the
martingale Benamou–Brenier problem asks for the martingale `M = M₀ + ∫ σ dB`, driven by a
`d`-dimensional Brownian motion `B`, from `μ` to `ν` that maximizes `E ∫₀¹ tr(σₜ) dt`. Its optimizer
is the *stretched Brownian motion* from `μ` to `ν`; the laws of its marginals form the *martingale
displacement interpolation*. Backhoff-Veraguas, Beiglböck, Huesmann and Källblad define these
objects and relate the dynamic problem to a static weak optimal transport problem.

This file states the definitions; their theory is not proved here.

## Encoding

* `ℝᵈ` is `EuclideanSpace ℝ (Fin d)`, and a matrix `σ ∈ ℝ^{d × d}` is a `Matrix (Fin d) (Fin d) ℝ`.
* A `d`-dimensional `F`-Brownian motion is a family of `d` real Brownian motions that are
  independent of one another, adapted to `F`, and whose joint increments after `s` are independent
  of `F s` (`IsFBrownianMotion`), the hypotheses that the Itô integral of
  `MathlibExt.Probability.ItoIntegral` takes in dimension one.
* The stochastic integral `∫ σ dB` is the repository's `L²` Itô integral
  `ProbabilityTheory.itoIntegral`, one real Brownian motion at a time: the `i`-th coordinate of
  `M` is `M₀ⁱ + ∑ⱼ ∫ σⁱʲ dBʲ` (`mbbProcess`). That integral is defined for integrands in
  `L²(P ⊗ dt)`, and every progressive such integrand is Itô-approximable
  (`ProbabilityTheory.isItoApproximable_of_isProgressive`), so the volatilities of the problem are
  the progressive `σ` with `E ∫₀¹ |σₜ|² dt < ∞`. A martingale `M` from `μ` to `ν` with finite second
  moments has such a volatility, by the Itô isometry, so this is the class of the page and of the
  source (a progressive `σ` with `M` a martingale) and not a restriction of it.
* "All filtered probability spaces" is a supremum over the spaces `Ω : Type u` of a fixed
  universe, with values in `EReal` (`martingaleBenamouBrenierValue`): the supremum over the empty
  class, which happens when no martingale joins `μ` to `ν`, is `⊥`.
* The static problem is `weakTransportValue`, with values in `ℝ≥0∞`: its inner supremum is
  nonnegative and the supremum over kernels is `0` when there are none.

## Main definitions

* `MathlibExt.Probability.MartingaleBenamouBrenier.IsConvexOrder`: the convex order.
* `MathlibExt.Probability.MartingaleBenamouBrenier.weakTransportValue`: the static value `WT`.
* `MathlibExt.Probability.MartingaleBenamouBrenier.IsFBrownianMotion`: `d`-dimensional
  `F`-Brownian motion.
* `MathlibExt.Probability.MartingaleBenamouBrenier.IsMBBFeasible`: a feasible point of the dynamic
  problem.
* `MathlibExt.Probability.MartingaleBenamouBrenier.martingaleBenamouBrenierValue`: the value `MT`.
* `MathlibExt.Probability.MartingaleBenamouBrenier.IsStretchedBrownianMotion`: an optimizer.
* `MathlibExt.Probability.MartingaleBenamouBrenier.IsMartingaleDisplacementInterpolation`: the laws
  of the optimizer.
* `MathlibExt.Probability.MartingaleBenamouBrenier.IsStandardStretchedBrownianMotion`: the
  martingales `E[∇Φ(B₁) | Fₜ]` of the Bass construction.

## Main results

* `MathlibExt.Probability.MartingaleBenamouBrenier.IsMBBFeasible.isConvexOrder`: if there is a
  feasible point from `μ` to `ν`, then `μ ≤_c ν`.

## References

* [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale Benamou–Brenier:
  a probabilistic perspective* (Sections 1.2, 1.6 and 2; arXiv version
  2)][backhoffveraguas2019martingale] defines the problem (MBB) and (2.1) (pp. 2 and 7), the
  stretched Brownian motion and the martingale displacement interpolation (Definition 1.6, p. 3),
  the standard stretched Brownian motion (Definition 1.8, p. 3), the convex order (Section 1.6,
  p. 6), and the weak transport problem (WOT) (Section 2, p. 7).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace MathlibExt.Probability.MartingaleBenamouBrenier

section ConvexOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The convex order.** Two measures `μ` and `ν` on a normed space `E` are in convex order,
`μ ≤_c ν`, when `∫ φ dμ ≤ ∫ φ dν` for every convex `φ : E → ℝ` that is integrable with respect
to both. The source asks it for every convex real-valued `φ`. For probability measures with finite
first moments on a finite-dimensional space the two agree: a convex `φ` is the increasing limit of
maxima of finitely many affine functions, which are integrable for both measures, and monotone
convergence passes the inequality to the limit.

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Section 1.6, Notation, p. 6; arXiv version
2)][backhoffveraguas2019martingale]. -/
def IsConvexOrder (μ ν : Measure E) : Prop :=
  ∀ φ : E → ℝ, ConvexOn ℝ Set.univ φ → Integrable φ μ → Integrable φ ν →
    ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν

end ConvexOrder

section Static

variable {d : ℕ}

/-- **The static martingale Benamou–Brenier problem** `WT(μ, ν)`, as a weak optimal transport
problem: the supremum, over the kernels `(πₓ)` on `ℝᵈ` with `∫ y πₓ(dy) = x` for `μ`-a.e. `x` and
`∫ μ(dx) πₓ = ν`, of `∫ μ(dx) sup_{q ∈ Π(πₓ, γᵈ)} ∫ m · b q(dm, db)`, where `Π(πₓ, γᵈ)` is the set
of couplings of `πₓ` and the standard Gaussian measure `γᵈ`.

The value is an extended nonnegative real: the inner supremum is `≥ 0` (the product coupling has
`∫ m · b = 0`), the outer integral is the lower Lebesgue integral, which does not require the
inner supremum to be measurable in `x`, and the supremum over the empty set of kernels is `0`. For
`ν` with finite second moment, `πₓ` has finite second moment for `μ`-almost every `x`, and for such
`x` the integrals `∫ m · b dq` converge absolutely by the Cauchy–Schwarz inequality.

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Section 2, (WOT), p. 7; arXiv version
2)][backhoffveraguas2019martingale]. -/
noncomputable def weakTransportValue (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ (π : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (_ : IsMarkovKernel π)
    (_ : ∀ᵐ x ∂μ, Integrable id (π x) ∧ ∫ y, y ∂π x = x)
    (_ : μ.bind π = ν),
    ∫⁻ x, ⨆ (q : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (_ : IsProbabilityMeasure q ∧ q.map Prod.fst = π x ∧
        q.map Prod.snd = stdGaussian (EuclideanSpace ℝ (Fin d))),
      ENNReal.ofReal (∫ p, inner ℝ p.1 p.2 ∂q) ∂μ

end Static

section Dynamic

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **A `d`-dimensional Brownian motion with respect to a filtration.** The family
`B = (B¹, …, Bᵈ)` consists of real Brownian motions (`IsBrownianReal`, so `B j 0 = 0` almost
surely and the paths are continuous almost surely) adapted to `F`, independent of one another, and
such that for `s ≤ t` the increment `(Bʲ t - Bʲ s)ⱼ` is independent of `F s`. This makes each
component an `F`-Brownian motion in the sense of the hypotheses of
`ProbabilityTheory.itoIntegral`.

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Section 2, the paragraph after (2.1), p. 7; arXiv
version 2)][backhoffveraguas2019martingale] uses a `d`-dimensional `F`-Brownian motion `B`. -/
structure IsFBrownianMotion (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (B : Fin d → ℝ≥0 → Ω → ℝ) : Prop where
  /-- Each component is a real Brownian motion. -/
  brownian : ∀ j, IsBrownianReal (B j) P
  /-- Each component is adapted to the filtration. -/
  adapted : ∀ j, Adapted F (B j)
  /-- The vector of increments after `s` is independent of the past `F s`. -/
  indep_increment : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω j ↦ B j t ω - B j s ω) inferInstance) (F s) P
  /-- The component processes are independent of one another. -/
  indep_components : iIndepFun (fun j ω t ↦ B j t ω) P

/-- **The martingale driven by a volatility.** For a filtered probability space `(Ω, F, P)` with
Brownian motions `B¹, …, Bᵈ`, a volatility `σ`, and an initial value `M₀`, the process `M` with
`Mⁱₜ = M₀ⁱ + ∑ⱼ ∫₀ᵗ σⁱʲ dBʲ`, where each stochastic integral is the repository's Itô integral
`ProbabilityTheory.itoIntegral` (a version, as the integral is defined up to a null set at each
time).

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Section 1.2, (MBB), p. 2; arXiv version
2)][backhoffveraguas2019martingale]. -/
noncomputable def mbbProcess (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : Fin d → ℝ≥0 → Ω → ℝ)
    (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (M₀ : Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
    (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ M₀ ω i + ∑ j, itoIntegral P F (B j) (fun s ω ↦ σ s ω i j) t ω

/-- **The cost of a volatility.** `E ∫₀¹ tr(σₜ) dt`, the objective of the martingale
Benamou–Brenier problem.

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Section 1.2, (MBB), p. 2; arXiv version
2)][backhoffveraguas2019martingale]. -/
noncomputable def mbbCost (P : Measure Ω) (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ ω, (∫ t in Set.Ioc (0 : ℝ) 1, Matrix.trace (σ t.toNNReal ω)) ∂P

/-- **A feasible point of the martingale Benamou–Brenier problem.** On the filtered probability
space `(Ω, F, P)`, `B` is a `d`-dimensional `F`-Brownian motion, `σ` is an `F`-progressive process
with values in `ℝ^{d × d}` with `E ∫₀¹ (σⁱʲ)² dt < ∞`, `M₀` is `F 0`-measurable, and the process
`M = M₀ + ∫ σ dB` (`mbbProcess`) is a martingale on `[0, 1]` (the process stopped at time `1`) with
`M₀ ∼ μ` and `M₁ ∼ ν`. The square integrability of `σ` is added here, so that the stochastic
integrals are the repository's `L²` Itô integrals; for `μ`, `ν` with finite second moments every
feasible point of the source satisfies it, by the Itô isometry.

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Section 2, (2.1) and the paragraph after it, p. 7;
arXiv version 2)][backhoffveraguas2019martingale]. -/
structure IsMBBFeasible (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B : Fin d → ℝ≥0 → Ω → ℝ)
    (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (M₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The space carries a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- `B` is a `d`-dimensional `F`-Brownian motion. -/
  brownian : IsFBrownianMotion P F B
  /-- The initial value is known at time `0`. -/
  initial_measurable : Measurable[F 0] M₀
  /-- The volatility is progressive. -/
  progressive : ∀ i j, IsProgressive F (fun t ω ↦ σ t ω i j)
  /-- The volatility is square integrable on `[0, 1]`, so that the Itô integrals are defined. This
  is added here so that the integrals are the repository's `L²` Itô integrals; for `μ`, `ν` with
  finite second moments every feasible point of the source satisfies it (Itô isometry). -/
  square_integrable : ∀ i j,
    ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖σ u.toNNReal ω i j‖ₑ ^ 2) ∂P ≠ ∞
  /-- The process `M₀ + ∫ σ dB`, stopped at time `1`, is a martingale. -/
  martingale : Martingale (fun t ↦ mbbProcess P F B σ M₀ (min t 1)) F P
  /-- `M₀ ∼ μ`. -/
  law_initial : P.map M₀ = μ
  /-- `M₁ ∼ ν`. -/
  law_terminal : P.map (mbbProcess P F B σ M₀ 1) = ν

/-- **The martingale Benamou–Brenier problem** `MT(μ, ν)`: the supremum of the costs
`E ∫₀¹ tr(σₜ) dt` of the feasible points `(Ω, F, P, B, σ, M₀)`, `M = M₀ + ∫ σ dB` a martingale from
`μ` to `ν`, over all filtered probability spaces with `Ω : Type u`. It is `⊥` when there is none,
in particular when `μ` and `ν` are not in convex order (`IsMBBFeasible.isConvexOrder`).

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Section 1.2, (MBB), p. 2, and Section 2, (2.1),
p. 7; arXiv version 2)][backhoffveraguas2019martingale]. -/
noncomputable def martingaleBenamouBrenierValue.{u} {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : EReal :=
  sSup {c : EReal | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B : Fin d → ℝ≥0 → Ω → ℝ)
    (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (M₀ : Ω → EuclideanSpace ℝ (Fin d)),
    IsMBBFeasible μ ν P F B σ M₀ ∧ c = ((mbbCost P σ : ℝ) : EReal)}

/-- **Stretched Brownian motion.** A feasible point `(Ω, F, P, B, σ, M₀)` of the martingale
Benamou–Brenier problem from `μ` to `ν` is an optimizer, and its martingale `M = M₀ + ∫ σ dB`
(`mbbProcess`) is a stretched Brownian motion, when its cost is the value `MT(μ, ν)` of the
problem over the spaces of universe `u`. For `μ`, `ν` with finite second moments in convex
order, the source shows that an optimizer exists and is unique in law; neither is part of this
definition.

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Theorem 1.5 and Definition 1.6, pp. 2–3; arXiv
version 2)][backhoffveraguas2019martingale]. -/
def IsStretchedBrownianMotion.{u} {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (B : Fin d → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (M₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMBBFeasible μ ν P F B σ M₀ ∧
    ((mbbCost P σ : ℝ) : EReal) = martingaleBenamouBrenierValue.{u} μ ν

/-- **Martingale displacement interpolation.** The measure `ρ` is `[μ, ν]ₜ`, the law at time
`t ∈ [0, 1]` of a stretched Brownian motion `M*` from `μ` to `ν` on a space of universe `u`:
`ρ = law(M*ₜ)`.

Source claims: for `μ`, `ν` with finite second moments in convex order the optimizer is unique in
law (Theorem 1.5), so `ρ` does not depend on the choice of `M*`.

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Definition 1.6, (1.5), p. 3; arXiv version
2)][backhoffveraguas2019martingale]. -/
def IsMartingaleDisplacementInterpolation.{u} {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ≥0) (ρ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  t ≤ 1 ∧ ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (B : Fin d → ℝ≥0 → Ω → ℝ) (σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (M₀ : Ω → EuclideanSpace ℝ (Fin d)),
    IsStretchedBrownianMotion.{u} μ ν P F B σ M₀ ∧ P.map (mbbProcess P F B σ M₀ t) = ρ

/-- **Standard stretched Brownian motion.** On a filtered probability space `(Ω, F, P)`, a
continuous (on `[0, 1]`) `ℝᵈ`-valued process `M` is a standard stretched Brownian motion from `μ`
to `ν` when it is a martingale on `[0, 1]` with `M₀ ∼ μ`, and there are a probability measure `α`
on `ℝᵈ` and a convex function `Φ : ℝᵈ → ℝ` whose gradient pushes `α ∗ γᵈ` forward to `ν`
(`γᵈ` the standard Gaussian measure), and a Brownian motion `B = B₀ + W` started at `B₀ ∼ α`
(`W` a `d`-dimensional `F`-Brownian motion, `B₀` an `F 0`-measurable variable), such that
`∇Φ(B₁)` is integrable and `Mₜ = E[∇Φ(B₁) | Fₜ]` almost surely for `t ∈ [0, 1]`. The
integrability is required because Lean's conditional expectation of a non-integrable function is
`0`.

`gradient Φ` is the gradient of `Φ` where `Φ` is differentiable, which is almost everywhere with
respect to the absolutely continuous measure `α ∗ γᵈ` for a convex `Φ`.

Source: [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S. Källblad, *Martingale
Benamou–Brenier: a probabilistic perspective* (Definition 1.8, p. 3; arXiv version
2)][backhoffveraguas2019martingale]. -/
def IsStandardStretchedBrownianMotion (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsProbabilityMeasure P ∧ (∀ ω, ContinuousOn (fun t ↦ M t ω) (Set.Icc 0 1)) ∧
    Martingale (fun t ↦ M (min t 1)) F P ∧ P.map (M 0) = μ ∧
    ∃ (α : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure α)
      (Φ : EuclideanSpace ℝ (Fin d) → ℝ),
      ConvexOn ℝ Set.univ Φ ∧
      (α ∗ stdGaussian (EuclideanSpace ℝ (Fin d))).map (gradient Φ) = ν ∧
      ∃ (W : Fin d → ℝ≥0 → Ω → ℝ) (B₀ : Ω → EuclideanSpace ℝ (Fin d)),
        IsFBrownianMotion P F W ∧ Measurable[F 0] B₀ ∧ P.map B₀ = α ∧
        Integrable (fun ω ↦ gradient Φ (B₀ ω + WithLp.toLp 2 fun j ↦ W j 1 ω)) P ∧
        ∀ t ≤ 1, M t =ᵐ[P]
          P[fun ω ↦ gradient Φ (B₀ ω + WithLp.toLp 2 fun j ↦ W j 1 ω) | F t]

section Props

variable {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {B : Fin d → ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {M₀ : Ω → EuclideanSpace ℝ (Fin d)}

-- Each component of a `d`-dimensional `F`-Brownian motion has increments independent of `F s`.
theorem IsFBrownianMotion.indep_increment_apply (h : IsFBrownianMotion P F B) (j : Fin d)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ B j t ω - B j s ω) inferInstance) (F s) P := by
  refine indep_of_indep_of_le_left (h.indep_increment s t hst) ?_
  have : (fun ω ↦ B j t ω - B j s ω) =
      (fun v : Fin d → ℝ ↦ v j) ∘ (fun ω j ↦ B j t ω - B j s ω) := rfl
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply j).comap_le

-- The Itô integral at time `0` vanishes almost surely, by the Itô isometry.
theorem IsMBBFeasible.itoIntegral_zero_ae (h : IsMBBFeasible μ ν P F B σ M₀) (i j : Fin d) :
    itoIntegral P F (B j) (fun s ω ↦ σ s ω i j) 0 =ᵐ[P] 0 := by
  have := h.isProbabilityMeasure
  have hR : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) ((0 : ℝ≥0) : ℝ), ‖σ u.toNNReal ω i j‖ₑ ^ 2) ∂P = 0 :=
    (lintegral_congr fun ω ↦ (by
      rw [NNReal.coe_zero, Set.Ioc_self, Measure.restrict_empty, lintegral_zero_measure] :
        (∫⁻ u in Set.Ioc (0 : ℝ) ((0 : ℝ≥0) : ℝ), ‖σ u.toNNReal ω i j‖ₑ ^ 2) = 0)).trans
      lintegral_zero
  have hsq := lintegral_itoIntegral_sq_of_isProgressive (h.brownian.brownian j).toIsPreBrownianReal
    (h.brownian.adapted j) (h.brownian.indep_increment_apply j) (h.progressive i j) 0
    (by rw [hR]; exact ENNReal.zero_ne_top)
  rw [hR] at hsq
  have hmeas := (memLp_itoIntegral P F (B j) (fun s ω ↦ σ s ω i j) 0).aestronglyMeasurable
  have := (lintegral_eq_zero_iff' (hmeas.eNorm.pow_const 2)).1 hsq
  filter_upwards [this] with ω hω
  simpa using hω

-- The martingale of a feasible point starts at `M₀`, almost surely.
theorem IsMBBFeasible.mbbProcess_zero_ae (h : IsMBBFeasible μ ν P F B σ M₀) :
    mbbProcess P F B σ M₀ 0 =ᵐ[P] M₀ := by
  have hall := ae_all_iff.2 fun i : Fin d ↦ ae_all_iff.2 fun j : Fin d ↦ h.itoIntegral_zero_ae i j
  filter_upwards [hall] with ω hω
  ext i
  simp [mbbProcess, fun j ↦ hω i j]

/-- **A feasible point forces the convex order.** If the martingale `M₀ + ∫ σ dB` of a feasible
point of the martingale Benamou–Brenier problem runs from `μ` to `ν`, then `μ ≤_c ν`: the case of
the conditional Jensen inequality `φ(M₀) = φ(E[M₁ | F₀]) ≤ E[φ(M₁) | F₀]`, integrated. So the
problem has no feasible point unless `μ` and `ν` are in convex order, as in the source.

Source: derived here, from the conditional Jensen inequality; the necessity of the convex order is
standard (Strassen's theorem, which [J. Backhoff-Veraguas, M. Beiglböck, M. Huesmann and S.
Källblad, *Martingale Benamou–Brenier: a probabilistic perspective* (Section 1.6, p. 6; arXiv
version 2)][backhoffveraguas2019martingale] cites for the converse). -/
theorem IsMBBFeasible.isConvexOrder (h : IsMBBFeasible μ ν P F B σ M₀) :
    IsConvexOrder μ ν := by
  have := h.isProbabilityMeasure
  intro φ hφ hφμ hφν
  have hM₀ : Measurable M₀ := h.initial_measurable.mono (F.le 0) le_rfl
  have hφcont : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
  have h1 : Integrable (mbbProcess P F B σ M₀ 1) P := by
    simpa using h.martingale.integrable 1
  have hcond : P[mbbProcess P F B σ M₀ 1 | F 0] =ᵐ[P] M₀ := by
    have := h.martingale.condExp_ae_eq (zero_le_one' ℝ≥0)
    simp only [min_self, zero_le_one, min_eq_left] at this
    exact this.trans h.mbbProcess_zero_ae
  have hφM₁ : Integrable (φ ∘ mbbProcess P F B σ M₀ 1) P := by
    have hm : AEMeasurable (mbbProcess P F B σ M₀ 1) P := h1.aemeasurable
    refine (integrable_map_measure hφcont.aestronglyMeasurable hm).1 ?_
    rwa [h.law_terminal]
  have hφM₀ : Integrable (φ ∘ M₀) P := by
    refine (integrable_map_measure hφcont.aestronglyMeasurable hM₀.aemeasurable).1 ?_
    rwa [h.law_initial]
  have hjensen := hφ.map_condExp_le_of_finiteDimensional (F.le 0) h1 hφM₁
  have hφc : Integrable (φ ∘ P[mbbProcess P F B σ M₀ 1 | F 0]) P :=
    hφM₀.congr (hcond.symm.mono fun ω hω ↦ by simp [Function.comp, hω])
  calc ∫ x, φ x ∂μ = ∫ ω, φ (M₀ ω) ∂P := by
        rw [← h.law_initial, integral_map hM₀.aemeasurable hφcont.aestronglyMeasurable]
    _ = ∫ ω, φ (P[mbbProcess P F B σ M₀ 1 | F 0] ω) ∂P :=
        integral_congr_ae (hcond.symm.mono fun ω hω ↦ by simp [hω])
    _ ≤ ∫ ω, P[φ ∘ mbbProcess P F B σ M₀ 1 | F 0] ω ∂P :=
        integral_mono_ae hφc integrable_condExp hjensen
    _ = ∫ ω, φ (mbbProcess P F B σ M₀ 1 ω) ∂P := integral_condExp (F.le 0)
    _ = ∫ x, φ x ∂ν := by
        rw [← h.law_terminal, integral_map (h1.aemeasurable) hφcont.aestronglyMeasurable]

end Props

end Dynamic

end MathlibExt.Probability.MartingaleBenamouBrenier
