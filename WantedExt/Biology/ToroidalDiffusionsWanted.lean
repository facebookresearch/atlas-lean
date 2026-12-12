/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.MolecularEvolution.ToroidalDiffusionLaws

/-! # Wrapped Langevin identification and the WOU comparison

The theorem is about wrapping the *periodic Langevin* lift. The linear Euclidean
OU drift does not descend to the torus; its stationary wrapped conditional law
is the WOU approximation and is not asserted to be a Markov transition semigroup.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Proposition 1,
Eq. (8), Eq. (12), and Corollary 1(i)–(iii).
-/

@[expose] public section

open Matrix Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace WantedExt.Biology.ToroidalDiffusionsWanted

open Domains.Biology.MolecularEvolution.ToroidalDiffusions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The cellwise Gaussian series and its winding first moments converge, and
the wrapped normal is a positive smooth toroidal probability density.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1
(the wrapped normal density and Eq. (8)).
-/
theorem_wanted wrapped_normal_density_and_moments (C : Matrix ι ι ℝ) (hC : C.PosDef) (μ : Point ι) :
    IsToroidalDensity (wrappedDensity C μ) ∧ C2Holder (wrappedDensity C μ) ∧
    (∀ x, Summable fun k : ι → ℤ => gaussianDensity C (x - μ + turn k)) ∧
    (∀ x i, Summable fun k : ι → ℤ => windingWeight C μ x k * turn k i) ∧
    torusLaw (wrappedDensity C μ) = Measure.map wrap
      (volume.withDensity fun x => ENNReal.ofReal (gaussianDensity C (x - μ)))

/-- The periodic Langevin lift produces the unique ergodic time-reversible
transition family with the given toroidal density and positive-definite diffusion
tensor among continuous-periodic-drift lifts. We use Proposition 1 with the
corrected Lebesgue-density drift, equivalent to the corrected Riemannian form.

Derived here: for uniqueness from every initial angle, the continuous competing
drift lets the stationary current identity extend from almost everywhere to all
points. No all-start claim is made for merely measurable competing drifts.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Proposition 1
and the diffusion metric in Eq. (5).
-/
theorem_wanted reversible_langevin_wrapping_unique (f : Point ι → ℝ)
    (V : Point ι → Matrix ι ι ℝ) (hf : IsToroidalDensity f) (hf₂ : C2Holder f)
    (hV : IsPeriodic V) (hV₂ : ∀ i j, C2Holder (fun x => V x i j))
    (hPos : ∀ x, (V x).PosDef) :
    ∃ K : ℝ≥0 → Kernel (Torus ι) (Torus ι),
      RealizesWrappedDiffusion (langevinDrift f V) V K ∧
      ∀ L, ReversibleErgodicDiffusion V (torusLaw f) L ↔ L = K

/-- The log-score drift of the wrapped normal is exactly Eq. (8), and the
resulting periodic lift gives the toroidal OU analogue with stationary wrapped
normal law and constant positive-definite diffusion tensor `Σ`. Uniqueness
is among continuous-periodic-drift lifts as in the corrected Proposition 1.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.1,
Eqs. (6)–(8) and Proposition 1.
-/
theorem_wanted wrapped_normal_langevin_identification (p : OUParameters ι) :
    langevinDrift (wrappedDensity (stationaryCov p) p.mean) (fun _ => p.noise) =
      wrappedNormalDrift p ∧
    ∃ K : ℝ≥0 → Kernel (Torus ι) (Torus ι),
      RealizesWrappedDiffusion (wrappedNormalDrift p) (fun _ => p.noise) K ∧
      ∀ L, ReversibleErgodicDiffusion (fun _ => p.noise) (wnStationary p) L ↔ L = K

/-- At positive time the OU covariance is positive definite. The WOU mixture is
a version of the conditional law of the wrapped stationary OU pair, with the
wrapped normal as its first marginal. This is a two-time assertion, not a
Chapman–Kolmogorov assertion for the mixture.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2.2.2 before
Eq. (12) and the winding-mixture construction that follows Eq. (12).
-/
theorem_wanted wrapped_ou_conditional_law (p : OUParameters ι) (t : ℝ≥0) (ht : 0 < t) :
    (transitionCov p t).PosDef ∧ (∀ θ, IsProbabilityMeasure (wouLaw p t θ)) ∧
    (∀ B : Set (Torus ι), MeasurableSet B → Measurable (fun θ => wouLaw p t θ B)) ∧
    ∀ A B : Set (Torus ι), MeasurableSet A → MeasurableSet B →
      wouPairLaw p t (A ×ˢ B) = ∫⁻ θ in A, wouLaw p t θ B ∂(wnStationary p)

/-- The exact WN transitions and the stationary-winding WOU conditional laws
both converge to the starting point as time decreases to zero and to the
stationary wrapped normal as time goes to infinity. Convergence in distribution
to the fixed initial point is the marginal-law equivalent of convergence in
probability to that point.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Corollary 1(i)–(ii).
-/
theorem_wanted wrapped_ou_matches_limits (p : OUParameters ι)
    (K : ℝ≥0 → Kernel (Torus ι) (Torus ι))
    (hK : RealizesWrappedDiffusion (wrappedNormalDrift p) (fun _ => p.noise) K)
    (θ : Torus ι) :
    WeakLimit (fun t => K t θ) (𝓝[>] (0 : ℝ≥0)) (Measure.dirac θ) ∧
    WeakLimit (fun t => wouLaw p t θ) (𝓝[>] (0 : ℝ≥0)) (Measure.dirac θ) ∧
    WeakLimit (fun t => K t θ) atTop (wnStationary p) ∧
    WeakLimit (fun t => wouLaw p t θ) atTop (wnStationary p)

/-- The WOU approximation obeys the same detailed-balance relation as the exact
WN process, in its pointwise density form. This makes no claim of semigroup
composition or equality of the WOU and WN transitions at finite time.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Corollary 1(iii).
-/
theorem_wanted wrapped_ou_detailed_balance (p : OUParameters ι)
    (t : ℝ) (ht : 0 < t) (x y : Point ι) :
    wrappedDensity (stationaryCov p) p.mean x * wrappedOUTransition p t x y =
      wrappedDensity (stationaryCov p) p.mean y * wrappedOUTransition p t y x

end WantedExt.Biology.ToroidalDiffusionsWanted
