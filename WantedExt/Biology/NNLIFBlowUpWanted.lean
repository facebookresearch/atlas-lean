/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Biology.NNLIFBlowUpWanted

open MeasureTheory
open scoped ContDiff

/-- Smooth tests on the closed voltage-time domain, with uniformly bounded values, time
derivative, second voltage derivative and voltage times the first voltage derivative on its
interior. This bounded-test convention makes the time and endpoint pairings in Definition 2.1
of Cáceres–Carrillo–Perthame finite for `L¹` densities without extra tail moments. That
definition takes the tests `φ ∈ C^∞((-∞, V_F] × [0, T])` with `∂²φ/∂v²` and `v ∂φ/∂v` bounded;
this class also bounds the values and the time derivative. -/
def IsAdmissibleTest (V_F T : ℝ) (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ φ (Set.Iic V_F ×ˢ Set.Icc 0 T) ∧
    ∃ C : ℝ, ∀ v ∈ Set.Iio V_F, ∀ t ∈ Set.Ioo 0 T,
      |φ (v, t)| ≤ C ∧
        |deriv (fun s => φ (v, s)) t| ≤ C ∧
        |iteratedDeriv 2 (fun w => φ (w, t)) v| ≤ C ∧
        |v * deriv (fun w => φ (w, t)) v| ≤ C

/-- The integrand `p(v,t) [-∂ₜφ - h(v, N(t)) ∂ᵥφ - a(N(t)) ∂ᵥ²φ]` of the NNLIF weak formulation,
Cáceres–Carrillo–Perthame, Definition 2.1, eq. (2.1). -/
noncomputable def weakIntegrand (h : ℝ → ℝ → ℝ) (a : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  p x.2 x.1 * (-deriv (fun s => φ (x.1, s)) x.2 -
    h x.1 (N x.2) * deriv (fun w => φ (w, x.2)) x.1 -
    a (N x.2) * iteratedDeriv 2 (fun w => φ (w, x.2)) x.1)

/-- A global NNLIF weak solution in the sense of Cáceres–Carrillo–Perthame, Definition 2.1,
tested against the bounded admissible tests. Definition 2.1 itself is stated for
`h(v,N) = -v + bN` and `a(N) = a₀ + a₁N`, with tests `φ ∈ C^∞((-∞, V_F] × [0, T])` such that
`∂²φ/∂v²` and `v ∂φ/∂v` are bounded; this notion tests against fewer functions (values and time
derivatives bounded too) and allows general `h` and `a`. The density has an
`L∞([0,∞); L¹(-∞,V_F))` representative, is nonnegative, and the firing rate is nonnegative and
locally integrable up to time zero. The finite pairings make (2.1) meaningful for the general
coefficients of Theorem 2.2. Its reset-minus-threshold term encodes reinjection, the absorbing
boundary and the outgoing flux weakly; the initial datum is imposed by the initial pairing,
without classical boundary traces of an `L¹` density. -/
structure IsGlobalWeakSolution (V_R V_F : ℝ) (h : ℝ → ℝ → ℝ) (a p₀ : ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ) : Prop where
  density_nonneg : ∀ t ∈ Set.Ici (0 : ℝ),
    ∀ᵐ v ∂(volume.restrict (Set.Iio V_F)), 0 ≤ p t v
  density_space : ∃ q : ℝ → Lp ℝ 1 (volume.restrict (Set.Iio V_F)),
    MemLp q ⊤ (volume.restrict (Set.Ici 0)) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), p t =ᵐ[volume.restrict (Set.Iio V_F)] q t
  firing_nonneg : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), 0 ≤ N t
  firing_locallyIntegrable : LocallyIntegrableOn N (Set.Ici 0)
  weak_formulation : ∀ T : ℝ, 0 < T → ∀ φ : ℝ × ℝ → ℝ,
    IsAdmissibleTest V_F T φ →
      IntegrableOn (weakIntegrand h a p N φ) (Set.Iio V_F ×ˢ Set.Ioo 0 T) ∧
      IntegrableOn (fun v => p₀ v * φ (v, 0)) (Set.Iio V_F) ∧
      IntegrableOn (fun v => p T v * φ (v, T)) (Set.Iio V_F) ∧
      IntegrableOn (fun t => N t * (φ (V_R, t) - φ (V_F, t))) (Set.Ioo 0 T) ∧
      (∫ t in Set.Ioo 0 T, ∫ v in Set.Iio V_F, weakIntegrand h a p N φ (v, t)) =
        (∫ t in Set.Ioo 0 T, N t * (φ (V_R, t) - φ (V_F, t))) +
          (∫ v in Set.Iio V_F, p₀ v * φ (v, 0)) -
          (∫ v in Set.Iio V_F, p T v * φ (v, T))

/-- **Finite-time blow-up for average-excitatory NNLIF networks.** For reset `V_R < V_F`, positive
connectivity `b` and a positive diffusion lower bound `a_m > 0`, assume `h(v,n) + v ≥ b n` for
`v ≤ V_F`, `n ≥ 0`, and `a(n) ≥ a_m` for `n ≥ 0`. If `μ > max (V_F / a_m) (1 / b)` and the initial
probability density has exponential moment at least `(exp (μ V_F) - exp (μ V_R)) / (b μ)`, there is
no global-in-time weak solution. This explicit, non-strict concentration threshold is the one in the
source's proof. Nonnegativity, integrability and unit mass of the initial datum are the model's
standing assumptions. The weak formulation uses smooth tests with bounded values and time
derivatives, as well as the source's voltage-derivative bounds; this convention ensures finite time
and endpoint pairings without imposing extra tail moments and retains the exponential multiplier.
The weak solutions considered carry finite weak pairings for general coefficients.

Source: M. J. Cáceres, J. A. Carrillo and B. Perthame, "Analysis of Nonlinear Noisy
Integrate&Fire Neuron Models: blow-up and steady states", Journal of Mathematical Neuroscience
1 (2011), 7, Definition 2.1 and Theorem 2.2, https://doi.org/10.1186/2190-8567-1-7;
preprint arXiv:1010.4683, https://doi.org/10.48550/arXiv.1010.4683. -/
public theorem_wanted not_exists_globalWeakSolution
    (V_R V_F b a_m μ : ℝ) (h : ℝ → ℝ → ℝ) (a p₀ : ℝ → ℝ)
    (hreset : V_R < V_F) (hb : 0 < b) (ha_m : 0 < a_m)
    (hdrift : ∀ v ∈ Set.Iic V_F, ∀ n : ℝ, 0 ≤ n → b * n ≤ h v n + v)
    (hdiffusion : ∀ n : ℝ, 0 ≤ n → a_m ≤ a n)
    (hμ : max (V_F / a_m) (1 / b) < μ)
    (hp₀_nonneg : ∀ᵐ v ∂(volume.restrict (Set.Iio V_F)), 0 ≤ p₀ v)
    (hp₀_integrable : IntegrableOn p₀ (Set.Iio V_F))
    (hp₀_mass : ∫ v in Set.Iio V_F, p₀ v = 1)
    (hconcentrated : (Real.exp (μ * V_F) - Real.exp (μ * V_R)) / (b * μ) ≤
      ∫ v in Set.Iio V_F, Real.exp (μ * v) * p₀ v) :
    ¬ ∃ (p : ℝ → ℝ → ℝ) (N : ℝ → ℝ), IsGlobalWeakSolution V_R V_F h a p₀ p N

end WantedExt.Biology.NNLIFBlowUpWanted
