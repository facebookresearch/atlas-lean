/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.ConcaveFold
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# The forced Allee model and the Lyapunov gap

The branches at the fold are the *positive* invariant graphs, not the identically zero solution.
We distinguish constructing regular extremal versions of these graphs from computing the
exponents once they have been constructed. The latter computation is insensitive to changing
representatives on a null set at each parameter; no common exceptional set in the parameter is
required of the original sections.
-/

@[expose] public section

open Filter MeasureTheory Set SkewProduct Topology
open scoped NNReal

namespace ForcedAllee

/-- For growth `r`, capacity `K`, threshold `S`, mortality `β`, amplitude `κ` and forcing value
 `z`, the population velocity at `x` is `(r/K²)x(K-x)(x-S) - (β+κz)x`. This expression is
 totalized at `K = 0`; the population model uses `r > 0` and `0 < S < K`.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, (2), arXiv:1904.06507v2. -/
noncomputable def velocity (r K S β κ z x : ℝ) : ℝ := r / K ^ 2 * x * (K - x) * (x - S) - (β + κ * z) * x

private theorem velocity_deriv (r K S β κ z x : ℝ) : deriv (velocity r K S β κ z) x =
    r / K ^ 2 * (-3 * x ^ 2 + 2 * (K + S) * x - K * S) - (β + κ * z) := by
  have d := (((((hasDerivAt_id x).const_mul (r / K ^ 2)).mul ((hasDerivAt_id x).const_sub K)).mul
    ((hasDerivAt_id x).sub_const S)).sub ((hasDerivAt_id x).const_mul (β + κ * z))).deriv
  convert d using 1 <;> dsimp [velocity] <;> ring

/-- At every real state and for all real coefficients the second state derivative of (2) is
 `(r/K²)(-6x+2(K+S))`, independent of mortality and of the forcing signal.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, §2.3 following (20), arXiv:1904.06507v2. -/
theorem velocity_deriv_two (r K S β κ z x : ℝ) :
    deriv (deriv (velocity r K S β κ z)) x = r / K ^ 2 * (-6 * x + 2 * (K + S)) := by
  rw [show deriv (velocity r K S β κ z) = _ from funext (velocity_deriv r K S β κ z)]
  have h := ((((((hasDerivAt_id x).pow 2).const_mul (-3)).add
    ((hasDerivAt_id x).const_mul (2 * (K + S)))).sub_const (K * S)).const_mul
    (r / K ^ 2)).sub_const (β + κ * z)
  convert h.deriv using 1 <;> dsimp <;> ring

/-- For `r > 0` and `0 < K`, any threshold, mortality, forcing amplitude and forcing value,
 the Allee velocity is strictly concave on the closed half-line starting at `(K+S)/3`.
 Its second derivative vanishes at that endpoint and is strictly negative in the interior.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, §2.3, arXiv:1904.06507v2. -/
theorem strictConcaveOn_velocity {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (S β κ z : ℝ) :
    StrictConcaveOn ℝ (Ici ((K + S) / 3)) (velocity r K S β κ z) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ici _)
  · unfold velocity
    fun_prop
  · intro x hx
    rw [interior_Ici] at hx
    change deriv (deriv (velocity r K S β κ z)) x < 0
    rw [velocity_deriv_two]
    exact mul_neg_of_pos_of_neg (div_pos hr (sq_pos_of_pos hK)) (by
      simp only [mem_Ioi] at hx
      linarith)

/-- The two admissible forcing path formulas over a base evolution `T` with law `μ` are:
 (i) the product of the `q`th powers of `(1+sin(2π(θᵢ+tνᵢ)))/2` for finitely many
 rationally independent frequencies, or (ii) `(1+sin(θ₀+Wₜ))/2` for a real Brownian motion
 under `μ`. The identity with `z(Tₜω)` holds a.e. for the entire forward path. Phases are
 real representatives, with the sine providing the periodic identification.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, (3), (4) and §2.4, arXiv:1904.06507v2. -/
def IsForcing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ≥0 → Ω → Ω)
    (z : Ω → ℝ) : Prop :=
  (∃ (d q : ℕ) (ν : Fin d → ℝ) (phase : Ω → Fin d → ℝ), 0 < d ∧ LinearIndependent ℚ ν ∧
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, z (T t ω) =
      ∏ i, ((1 + Real.sin (2 * Real.pi * (phase ω i + t * ν i))) / 2) ^ q) ∨
  (∃ (W : ℝ≥0 → Ω → ℝ) (phase : Ω → ℝ), ProbabilityTheory.IsBrownianReal W μ ∧
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, z (T t ω) = (1 + Real.sin (phase ω + W t ω)) / 2)

/-- A forward skew-product realization of the forced Allee equation uses a measure-preserving
 base semigroup `T`, either forcing of (3)–(4), and a nonnegative-state solution cocycle `ξ`:
 `ξ₀(x)=x`, `ξₛ₊ₜ(ω,x)=ξₜ(Tₛω,ξₛ(ω,x))`, and its time derivative on `[0,∞)` is the velocity
 (2) at the current forcing and population. The fibre maps are defined on real inputs, with
 only nonnegative initial populations constrained by the ODE. The signal and each fixed-time
 fibre map are measurable. The equations hold pathwise almost surely.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, (2)–(4), (14)–(16), arXiv:1904.06507v2. -/
structure System (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (r K S κ : ℝ) where
  base : ℝ≥0 → Ω → Ω
  signal : Ω → ℝ
  fibre : ℝ → ℝ≥0 → Ω → ℝ → ℝ
  zero_base : ∀ ω, base 0 ω = ω
  add_base : ∀ s t ω, base (s + t) ω = base t (base s ω)
  preserves : ∀ t, MeasurePreserving (base t) μ μ
  forcing : IsForcing μ base signal
  measurable_signal : Measurable signal
  measurable_fibre : ∀ b t, Measurable (Function.uncurry (fibre b t))
  zero_fibre : ∀ᵐ ω ∂μ, ∀ b x, 0 ≤ x → fibre b 0 ω x = x
  nonneg_fibre : ∀ᵐ ω ∂μ, ∀ b t x, 0 ≤ x → 0 ≤ fibre b t ω x
  add_fibre : ∀ᵐ ω ∂μ, ∀ b s t x, 0 ≤ x →
    fibre b (s + t) ω x = fibre b t (base s ω) (fibre b s ω x)
  solves : ∀ᵐ ω ∂μ, ∀ b x, 0 ≤ x → ∀ t : ℝ≥0,
    HasDerivWithinAt (fun u : ℝ ↦ fibre b u.toNNReal ω x)
      (velocity r K S b κ (signal (base t ω)) (fibre b t ω x)) (Ici 0) (t : ℝ)

/-- For the Allee time-one maps on a probability base, suppose the lower and upper graphs
 have regular extremal representatives on the positive strip `[(K+S)/3, 2(K+S)/3]`, agreeing
 a.e. for each parameter sufficiently close to the critical parameter `c` from the left,
 including `c`. Both graph exponents converge from below. Distinct ordered critical sections
 a.e. give strictly negative stable and strictly positive unstable limits; identical critical
 sections a.e. give two zero limits. The representative hypothesis is geometric, requires
 strictly concave fibres and domination as in `SkewProduct.FoldBranches`, and assumes neither
 exponent signs nor convergence. The parameter window locates the fold, not this implication.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, Theorems 1 and 4.1, arXiv:1904.06507v2. -/
theorem System.lyapunovGap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r K S κ c : ℝ} (M : System Ω μ r K S κ) {lo hi : ℝ → Ω → ℝ}
    (h : ∃ l u, FoldBranches μ M.base M.fibre 1 (fun _ ↦ Icc ((K + S) / 3) (2 * (K + S) / 3))
      c l u ∧ ∀ᶠ b in 𝓝[≤] c, l b =ᵐ[μ] lo b ∧ u b =ᵐ[μ] hi b) :
    let rateS := fun b ↦ graphExponent μ (M.fibre b 1) (hi b)
    let rateU := fun b ↦ graphExponent μ (M.fibre b 1) (lo b)
    Tendsto rateS (𝓝[<] c) (𝓝 (rateS c)) ∧ Tendsto rateU (𝓝[<] c) (𝓝 (rateU c)) ∧
      ((∀ᵐ θ ∂μ, lo c θ < hi c θ) → rateS c < 0 ∧ 0 < rateU c) ∧
      (lo c =ᵐ[μ] hi c → rateS c = 0 ∧ rateU c = 0) := by
  obtain ⟨l, u, hg, he⟩ := h
  obtain ⟨hs, hu, hn, hz⟩ := hg.lyapunovGap
  have ec := mem_of_mem_nhdsWithin (show c ∈ Iic c from le_rfl) he
  have cong (b : ℝ) {φ ψ : Ω → ℝ} (heq : φ =ᵐ[μ] ψ) :
      graphExponent μ (M.fibre b 1) φ = graphExponent μ (M.fibre b 1) ψ :=
    integral_congr_ae (heq.mono fun θ hx ↦ by dsimp only; rw [hx])
  have e' := he.filter_mono (nhdsWithin_mono c Iio_subset_Iic_self)
  dsimp only
  rw [← cong c ec.1, ← cong c ec.2]
  refine ⟨hs.congr' (e'.mono fun b a ↦ cong b a.2), hu.congr' (e'.mono fun b a ↦ cong b a.1),
    fun hlt ↦ hn ?_, fun heq ↦ hz (ec.1.trans (heq.trans ec.2.symm))⟩
  filter_upwards [ec.1, ec.2, hlt] with θ h₁ h₂ hθ
  simpa only [h₁, h₂] using hθ

end ForcedAllee
