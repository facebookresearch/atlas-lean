/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.MolecularEvolution.WrappedNormalOU
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Probability laws and the toroidal diffusion martingale problem

A diffusion is represented by actual continuous paths with the indicated local
martingale generator and Markov transition kernels. For wrapping we use the
Euclidean lift with periodic coefficients, not an unwrapped linear OU drift.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1,
Proposition 1, Eq. (12), and Corollary 1.
-/

@[expose] public section

open Matrix Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace Domains.Biology.MolecularEvolution.ToroidalDiffusions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The half-open angular cell used for Lebesgue integrals of torus densities.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Definition 1 and §2.1. -/
def angularCell (ι : Type) : Set (Point ι) := {x | ∀ i, x i ∈ Ico (-Real.pi) Real.pi}

/-- The law obtained by integrating a density on one angular cell and pushing
forward through the quotient. The reference measure is not normalized Haar;
the source's density integrates to one against Lebesgue measure on the cell.

Derived here to give the toroidal law its quotient topology and measurable space.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1 after Eq. (6). -/
noncomputable def torusLaw (f : Point ι → ℝ) : Measure (Torus ι) :=
  Measure.map wrap ((volume.restrict (angularCell ι)).withDensity fun x => ENNReal.ofReal (f x))

/-- The stationary wrapped-normal law for the toroidal OU analogue.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (8). -/
noncomputable def wnStationary (p : OUParameters ι) : Measure (Torus ι) :=
  torusLaw (wrappedDensity (stationaryCov p) p.mean)

/-- The WOU conditional law at positive time. At zero it is a point mass, not a
Gaussian density with the singular zero covariance.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eq. (12)
and Corollary 1(i).
-/
noncomputable def wouLaw (p : OUParameters ι) (t : ℝ≥0) (θ : Torus ι) : Measure (Torus ι) :=
  if t = 0 then Measure.dirac θ else torusLaw (wrappedOUTransition p t (principal θ))

/-- The unwrapped joint law of the stationary Euclidean OU process at times
zero and `t > 0`, pushed forward by wrapping both positions.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.2.2, Eq. (12). -/
noncomputable def wouPairLaw (p : OUParameters ι) (t : ℝ) : Measure (Torus ι × Torus ι) :=
  Measure.map (fun z : Point ι × Point ι => (wrap z.1, wrap z.2))
    (volume.withDensity fun z => ENNReal.ofReal
      (gaussianDensity (stationaryCov p) (z.1 - p.mean) *
        gaussianDensity (transitionCov p t) (z.2 - transitionMean p t z.1)))

/-- The elliptic diffusion generator in Euclidean coordinates.

Derived here as the backward generator corresponding to the forward Eq. (4).

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eqs. (3)–(4). -/
noncomputable def diffusionGenerator (b : Point ι → Point ι) (V : Point ι → Matrix ι ι ℝ)
    (g : Point ι → ℝ) (x : Point ι) : ℝ :=
  (∑ i, b x i * axisDeriv i g x) + (1 / 2 : ℝ) *
    ∑ i, ∑ j, V x i j * axisDeriv i (axisDeriv j g) x

/-- The second derivatives are Hölder continuous, with some positive exponent.
The function itself is twice continuously differentiable.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Proposition 1. -/
def C2Holder (g : Point ι → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
    ∀ i j, ∃ K : ℝ, 0 ≤ K ∧ ∀ x y,
      |axisDeriv i (axisDeriv j g) x - axisDeriv i (axisDeriv j g) y| ≤ K * Real.rpow ‖x - y‖ α

/-- A toroidal density is positive, periodic, and normalized on one angular cell.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1 after Eq. (6)
and Proposition 1.
-/
def IsToroidalDensity (f : Point ι → ℝ) : Prop :=
  (∀ x, 0 < f x) ∧ IsPeriodic f ∧ IntegrableOn f (angularCell ι) ∧
    (∫ x in angularCell ι, f x) = 1

/-- The Markov property for a path with the given conditional transition kernels.
The identity is for all measurable target sets and times, conditional on the
past filtration, not just conditional on the one-time marginal.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2,
transition density before Eq. (4) and Definition 1.
-/
def HasTransitions {Ω : Type} {m : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → Torus ι)
    (K : ℝ≥0 → Kernel (Torus ι) (Torus ι)) : Prop :=
  ∀ s t : ℝ≥0, ∀ B : Set (Torus ι), MeasurableSet B →
    P[fun ω => B.indicator (fun _ => (1 : ℝ)) (X (s + t) ω) | F s] =ᵐ[P]
      fun ω => (K t (X s ω) B).toReal

/-- A continuous Euclidean diffusion from a deterministic starting point
satisfies the martingale problem for compactly supported `C²` tests. This basic
predicate only assumes measurability of the drift; the reversible uniqueness
class below separately requires continuity of its competing drifts.

Derived here as a weak, law-level version of Eq. (3), which is determined by
`V = σ σᵀ` rather than the choice of a matrix square root.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Eqs. (3)–(4). -/
def IsEuclideanDiffusion {Ω : Type} {m : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (b : Point ι → Point ι) (V : Point ι → Matrix ι ι ℝ)
    (x : Point ι) (X : ℝ≥0 → Ω → Point ι) : Prop :=
  Measurable b ∧ (∀ i j, Measurable (fun x => V x i j)) ∧ Adapted F X ∧
    (∀ᵐ ω ∂P, X 0 ω = x ∧ Continuous fun t => X t ω) ∧
    ∀ g : Point ι → ℝ, ContDiff ℝ 2 g → HasCompactSupport g →
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P, IntervalIntegrable
        (fun s : ℝ => diffusionGenerator b V g (X s.toNNReal ω)) volume 0 (t : ℝ)) ∧
      Martingale (fun t ω => g (X t ω) - g (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), diffusionGenerator b V g (X s.toNNReal ω)) F P

/-- A transition family of the wrapped diffusion for `b,V`. It is realized from
every lift of a starting angle by wrapping a Euclidean solution for those same
periodic coefficients. Its paths are continuous in the quotient topology.

Derived here using the martingale problem, so equality of the Markov transition
families identifies the process laws from every initial point.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Definition 1. -/
def RealizesWrappedDiffusion (b : Point ι → Point ι) (V : Point ι → Matrix ι ι ℝ)
    (K : ℝ≥0 → Kernel (Torus ι) (Torus ι)) : Prop :=
  IsPeriodic b ∧ IsPeriodic V ∧ (∀ t, IsMarkovKernel (K t)) ∧
    ∀ x : Point ι, ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : @Measure Ω m)
      (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → Point ι),
      IsProbabilityMeasure P ∧ IsEuclideanDiffusion P F b V x X ∧
        HasTransitions P F (fun t ω => wrap (X t ω)) K

/-- The measure `ν` is invariant under the transition measure at every time.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Proposition 1. -/
def IsStationary (K : ℝ≥0 → Kernel (Torus ι) (Torus ι)) (ν : Measure (Torus ι)) : Prop :=
  ∀ t B, MeasurableSet B → (∫⁻ x, K t x B ∂ν) = ν B

/-- Detailed balance as equality on measurable rectangles of the stationary
joint law at lag `t` and the law with its two times reversed.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Proposition 1
and Corollary 1(iii).
-/
def DetailedBalance (K : ℝ≥0 → Kernel (Torus ι) (Torus ι)) (ν : Measure (Torus ι)) : Prop :=
  ∀ t A B, MeasurableSet A → MeasurableSet B →
    (∫⁻ x in A, K t x B ∂ν) = ∫⁻ y in B, K t y A ∂ν

/-- Convergence of probability measures in distribution, tested against bounded
continuous functions on the torus.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Corollary 1(i)–(ii). -/
def WeakLimit (L : ℝ≥0 → Measure (Torus ι)) (atTime : Filter ℝ≥0)
    (ν : Measure (Torus ι)) : Prop :=
  ∀ g : Torus ι → ℝ, Continuous g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    Tendsto (fun t => ∫ x, g x ∂(L t)) atTime (𝓝 (∫ x, g x ∂ν))

/-- An ergodic, time-reversible diffusion with prescribed covariance and
stationary probability law, represented by Markov transition kernels of a
continuous wrapped lift with a continuous periodic drift. Its transitions
converge to the invariant law.

Derived here: drift continuity makes the stationary almost-everywhere current
identity usable for an all-start uniqueness statement when the density is positive.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Proposition 1
and Corollary 1(ii).
-/
def ReversibleErgodicDiffusion (V : Point ι → Matrix ι ι ℝ) (ν : Measure (Torus ι))
    (K : ℝ≥0 → Kernel (Torus ι) (Torus ι)) : Prop :=
  (∃ b, Continuous b ∧ RealizesWrappedDiffusion b V K) ∧
    IsProbabilityMeasure ν ∧ IsStationary K ν ∧
    DetailedBalance K ν ∧ ∀ θ, WeakLimit (fun t => K t θ) atTop ν

end Domains.Biology.MolecularEvolution.ToroidalDiffusions
