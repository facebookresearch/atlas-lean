/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold

/-!
# Exact integral formula for parameter sensitivity of reaction-network Markov chains

The sensitivity of the expected output of a stochastic reaction network is the expectation
of an explicit path functional (`sensitivity_eq_expectation`, Gupta–Khammash Theorem 2.3).
The construction reuses `JumpHold.inputMeasure`, `JumpHold.jumpTime`, `JumpHold.path` and
`ProbabilityTheory.ctmcJumpChain`. Its clock counts every reaction firing, including firings
that leave the state unchanged. At absorbing states the construction pads the clock with
fictitious rate-one self-loops; the sensitivity functional excludes those padded epochs.
-/

@[expose] public section

namespace WantedExt.Biology.ReactionNetworkSensitivityWanted

open MeasureTheory ProbabilityTheory BigOperators Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

/-- The 1-norm `‖x‖ = ∑ i, x i` of a count vector, as a real number. -/
noncomputable def stateNorm (d : ℕ) (x : Fin d → ℕ) : ℝ :=
  ∑ i, (x i : ℝ)

/-- Adding a stoichiometric jump to a count vector, coordinatewise in `ℤ`. Negative
coordinates are truncated to `0` (`Int.toNat`); under hypothesis `hC` of
`sensitivity_eq_expectation` the truncation never fires at a state with positive
propensity. -/
def addJump (d : ℕ) (x : Fin d → ℕ) (ζ : Fin d → ℤ) : Fin d → ℕ :=
  fun i => ((x i : ℤ) + ζ i).toNat

/-- The jump difference `Δ_ζ f (x) = f (x + ζ) - f x` of the output along a jump. -/
noncomputable def jumpDiff (d : ℕ) (f : (Fin d → ℕ) → ℝ) (ζ : Fin d → ℤ)
    (x : Fin d → ℕ) : ℝ :=
  f (addJump d x ζ) - f x

/-- Condition 2.1: polynomial growth, `|g x| ≤ C (1 + ‖x‖ ^ r)` for some `C, r > 0`. -/
def polyGrowth (d : ℕ) (g : (Fin d → ℕ) → ℝ) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ x, |g x| ≤ C * (1 + stateNorm d x ^ r)

/-- The total propensity `λ₀ (x, θ) = ∑ k, λ k x θ` (2.5), including reactions whose
stoichiometric jump is zero. -/
noncomputable def totalRate (d K : ℕ) (lam : Fin K → (Fin d → ℕ) → ℝ → ℝ)
    (x : Fin d → ℕ) (θ : ℝ) : ℝ :=
  ∑ k, lam k x θ

/-- The holding rate of the jump-hold chain: the total propensity, or the fictitious rate
`1` at an absorbing state (total propensity `0`), where the chain then jumps `x ↦ x`. -/
noncomputable def holdRate (d K : ℕ) (lam : Fin K → (Fin d → ℕ) → ℝ → ℝ)
    (x : Fin d → ℕ) (θ : ℝ) : ℝ :=
  if totalRate d K lam x θ = 0 then 1 else totalRate d K lam x θ

/-- The generator `𝔸_θ f (x) = ∑ k, λ k x θ * Δ_{ζ k} f x` (2.3). -/
noncomputable def generator (d K : ℕ) (ζ : Fin K → Fin d → ℤ)
    (lam : Fin K → (Fin d → ℕ) → ℝ → ℝ) (f : (Fin d → ℕ) → ℝ) (x : Fin d → ℕ)
    (θ : ℝ) : ℝ :=
  ∑ k, lam k x θ * jumpDiff d f (ζ k) x

open Classical in
/-- The law of the state after the next firing: reaction `k` is selected with probability
`λ k x θ / λ₀ x θ` and its successor is `x + ζ k`. A firing may leave the state unchanged.
At zero total rate the kernel is `PMF.pure x`, for the fictitious absorbing-state steps.
For invalid negative rates it also returns `PMF.pure x`; `hlam` excludes that case. -/
noncomputable def jumpPMF (d K : ℕ) (ζ : Fin K → Fin d → ℤ)
    (lam : Fin K → (Fin d → ℕ) → ℝ → ℝ) (θ : ℝ) (x : Fin d → ℕ) :
    PMF (Fin d → ℕ) :=
  if h : (∀ k, 0 ≤ lam k x θ) ∧ totalRate d K lam x θ ≠ 0 then
    (PMF.ofFintype (fun k => ENNReal.ofReal (lam k x θ / totalRate d K lam x θ))
      (by
        have hT : 0 ≤ totalRate d K lam x θ :=
          Finset.sum_nonneg fun k _ => h.1 k
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg (h.1 k) hT,
          ← Finset.sum_div]
        change ENNReal.ofReal (totalRate d K lam x θ / totalRate d K lam x θ) = 1
        rw [div_self h.2, ENNReal.ofReal_one])).map (fun k => addJump d x (ζ k))
  else PMF.pure x

/-- `Ψ_θ (x, f, t) = E [f (X t)]` for the chain started at `x` (2.7). The path and its
i.i.d. step law are the existing jump-hold construction, with total-propensity clocks. -/
noncomputable def psi (d K : ℕ) (ζ : Fin K → Fin d → ℤ)
    (lam : Fin K → (Fin d → ℕ) → ℝ → ℝ) (θ : ℝ) (x : Fin d → ℕ)
    (f : (Fin d → ℕ) → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, f (JumpHold.path (fun y => holdRate d K lam y θ) x ω t)
    ∂(JumpHold.inputMeasure (jumpPMF d K ζ lam θ))

/-- `R_θ (x, f, t, k)` (2.8): the integral over `s ∈ [0, t]` of
`(Ψ (x + ζ k) - Ψ x - Δ f x) e ^ (-λ₀ x (t - s))`. -/
noncomputable def responseR (d K : ℕ) (ζ : Fin K → Fin d → ℤ)
    (lam : Fin K → (Fin d → ℕ) → ℝ → ℝ) (θ : ℝ) (x : Fin d → ℕ)
    (f : (Fin d → ℕ) → ℝ) (t : ℝ) (k : Fin K) : ℝ :=
  ∫ s in (0)..t, ((psi d K ζ lam θ (addJump d x (ζ k)) f s - psi d K ζ lam θ x f s -
    jumpDiff d f (ζ k) x) * Real.exp (-totalRate d K lam x θ * (t - s)))

open Classical in
/-- `s_θ (f, T)` (2.9): the sensitivity random variable. The sum over `k` adds the time
integral of `∂λ/∂θ · Δf` and the terms `∂λ/∂θ · R_θ` at firing epochs `σ i < T` of the
time-change representation, with `σ 0 = 0`. An epoch `i > 0` counts when the previous state
has nonzero total propensity, even if the firing leaves the state unchanged. This includes
the firing entering an absorbing state and excludes subsequent fictitious self-loop epochs. -/
noncomputable def sensitivityVar (d K : ℕ) (ζ : Fin K → Fin d → ℤ)
    (lam : Fin K → (Fin d → ℕ) → ℝ → ℝ) (θ : ℝ) (f : (Fin d → ℕ) → ℝ) (T : ℝ)
    (x₀ : Fin d → ℕ) (ω : ℕ → ((Fin d → ℕ) → (Fin d → ℕ)) × ℝ) : ℝ :=
  let X := JumpHold.path (fun x => holdRate d K lam x θ) x₀ ω
  let Y := ctmcJumpChain x₀ ω
  let σ := JumpHold.jumpTime (fun x => holdRate d K lam x θ) x₀ ω
  ∑ k, ((∫ t in (0)..T, deriv (fun θ' => lam k (X t) θ') θ *
      jumpDiff d f (ζ k) (X t)) +
    (∑' i : ℕ, if σ i < T ∧
        (i = 0 ∨ totalRate d K lam (Y (i - 1)) θ ≠ 0) then
      deriv (fun θ' => lam k (Y i) θ') θ *
        responseR d K ζ lam θ (Y i) f (T - σ i) k
      else 0))

/-- `S_θ (f, T) = ∂/∂θ Ψ_θ (x₀, f, T)` (1.1): the parameter sensitivity. -/
noncomputable def sensitivity (d K : ℕ) (ζ : Fin K → Fin d → ℤ)
    (lam : Fin K → (Fin d → ℕ) → ℝ → ℝ) (θ : ℝ) (x₀ : Fin d → ℕ)
    (f : (Fin d → ℕ) → ℝ) (T : ℝ) : ℝ :=
  deriv (fun θ' => psi d K ζ lam θ' x₀ f T) θ

/-- **Exact integral formula for parameter sensitivity** (Gupta–Khammash, Theorem 2.3).
For a reaction network with `d` species and `K` reactions, stoichiometric jumps `ζ`,
propensities `λ`, output `f`, parameter value `θ`, initial state `x₀` and horizon `T ≥ 0`:
if `f` has polynomial growth (`hf`, Condition 2.1); each `λ k x` is `C²` near `θ` (`hA`,
Condition 2.2(A)); `λ` and `∂λ/∂θ` have polynomial growth (`hB1`–`hB2`); and for each
reaction there are positive `ε`, `C`, `r`, independent of the state, such that every state's
propensity is twice differentiable throughout `(θ - ε, θ + ε)` and its absolute second derivative
there is bounded by `C (1 + ‖x‖ ^ r)` (`hB3`, the finite local-supremum bound of Condition 2.2(B));
reactions cannot drive counts negative (`hC`, Condition 2.2(C)); the total rate of
population-increasing reactions grows at most linearly (`hD`, Condition 2.2(D)); and
propensities are nonnegative rates (`hlam`, as used by the Kurtz representation (2.4));
then the sensitivity is well defined, the variable `s_θ (f, T)` is integrable, and
`S_θ (f, T) = E [s_θ]`. The epochs in `sensitivityVar` are the firing epochs of the
time-change representation, including state-preserving firings and the initial epoch.

Source: A. Gupta and M. Khammash, "Unbiased estimation of parameter sensitivities for
stochastic chemical reaction networks", arXiv:1210.3475, Section 2, Conditions 2.1–2.2
and Theorem 2.3 (main result), Examples 2.4–2.5; Section 3 (estimation algorithm);
Section 4 (proof, Lemma 4.1). https://doi.org/10.48550/arXiv.1210.3475 -/
theorem_wanted sensitivity_eq_expectation (d K : ℕ) (ζ : Fin K → Fin d → ℤ)
    (lam : Fin K → (Fin d → ℕ) → ℝ → ℝ) (f : (Fin d → ℕ) → ℝ) (θ : ℝ)
    (x₀ : Fin d → ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hlam : ∀ k x θ', 0 ≤ lam k x θ')
    (hf : polyGrowth d f)
    (hA : ∀ k x, ∃ u ∈ 𝓝 θ, ContDiffOn ℝ 2 (fun θ' => lam k x θ') u)
    (hB1 : ∀ k, polyGrowth d (fun x => lam k x θ))
    (hB2 : ∀ k, polyGrowth d (fun x => deriv (fun θ' => lam k x θ') θ))
    (hB3 : ∀ k, ∃ ε C r : ℝ, 0 < ε ∧ 0 < C ∧ 0 < r ∧
      (∀ x, DifferentiableOn ℝ (lam k x) (Set.Ioo (θ - ε) (θ + ε)) ∧
        DifferentiableOn ℝ (deriv (lam k x)) (Set.Ioo (θ - ε) (θ + ε))) ∧
      ∀ x ξ, ξ ∈ Set.Ioo (θ - ε) (θ + ε) →
        |iteratedDeriv 2 (lam k x) ξ| ≤ C * (1 + stateNorm d x ^ r))
    (hC : ∀ k x, 0 < lam k x θ → ∀ i, 0 ≤ (x i : ℤ) + ζ k i)
    (hD : ∃ Cl > 0, ∀ x, ∑ k ∈ Finset.univ.filter (fun k => 0 < ∑ i, ζ k i),
      lam k x θ ≤ Cl * (1 + stateNorm d x)) :
    DifferentiableAt ℝ (fun θ' => psi d K ζ lam θ' x₀ f T) θ ∧
    Integrable (fun ω => sensitivityVar d K ζ lam θ f T x₀ ω)
      (JumpHold.inputMeasure (jumpPMF d K ζ lam θ)) ∧
    sensitivity d K ζ lam θ x₀ f T =
      ∫ ω, sensitivityVar d K ζ lam θ f T x₀ ω
        ∂(JumpHold.inputMeasure (jumpPMF d K ζ lam θ))

end WantedExt.Biology.ReactionNetworkSensitivityWanted
