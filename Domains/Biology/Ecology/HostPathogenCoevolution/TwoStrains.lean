/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HostPathogenCoevolution.AdaptiveDynamics
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two host strains or two pathogen strains

Two variants of the host–pathogen model of
`Domains.Biology.Ecology.HostPathogenCoevolution.Basic`, with total density `N` and mortality
`m(N) = m₀ + m₁ N`.

Two host strains with resistances `x₁₁` and `x₁₂` (susceptible densities `S₁`, `S₂`) share one
pathogen with virulence `x₂` (infected density `I`), `N = S₁ + S₂ + I`:

  `S₁' = b(x₁₁) S₁ - β(x₁₁ - x₂) S₁ I - m(N) S₁`,
  `S₂' = b(x₁₂) S₂ - β(x₁₂ - x₂) S₂ I - m(N) S₂`,
  `I' = β(x₁₁ - x₂) S₁ I + β(x₁₂ - x₂) S₂ I - α(x₂) I - m(N) I`

(`Params.IsSolutionTwoHosts`). One host with resistance `x₁` (susceptible density `S`) meets
two pathogen strains with virulences `x₂₁` and `x₂₂` (infected densities `I₁`, `I₂`),
`N = S + I₁ + I₂`:

  `S' = b(x₁) S - β(x₁ - x₂₁) S I₁ - β(x₁ - x₂₂) S I₂ - m(N) S`,
  `I₁' = β(x₁ - x₂₁) S I₁ - α(x₂₁) I₁ - m(N) I₁`,
  `I₂' = β(x₁ - x₂₂) S I₂ - α(x₂₂) I₂ - m(N) I₂`

(`Params.IsSolutionTwoPathogens`). The first describes the host community after the branching
of host resistance, and both describe a resident strain and a mutant strain.

## Main results

With `m₀, m₁ > 0`:

* `Params.twoHost_globallyAsymptoticallyStable`: if `β(x₁₁ - x₂), β(x₁₂ - x₂) > 0` differ and
  `(S₁*, S₂*, I*)` is an equilibrium of the two-host model with positive components, it is
  Lyapunov stable and attracts every solution starting in the open positive orthant.
* `Params.hostInvasion_substitution`: if `b` and `β` are continuously differentiable near `x₁`
  and `x₁ - x₂`, `b(x₁), α(x₂), β(x₁ - x₂) > 0`, `R₀(x₁, x₂) > 1` and `g₁(x₁, x₂) ≠ 0`, then
  every nearby mutant host `y₁` that can invade the resident replaces it: in the two-host model
  with strains `x₁` and `y₁`, the mutant-only equilibrium `(0, S*(y₁, x₂), I*(y₁, x₂))` is
  Lyapunov stable relative to `{S₁ ≥ 0, S₂ > 0, I > 0}` and attracts every solution with
  `S₁(0) ≥ 0`, `S₂(0) > 0` and `I(0) > 0`.
* `Params.pathogenInvasion_substitution`: likewise for a nearby mutant pathogen `y₂`, when `α`
  and `β` are continuously differentiable near `x₂` and `x₁ - x₂` and `g₂(x₁, x₂) ≠ 0`, in the
  two-pathogen model with strains `x₂` and `y₂`, relative to `{S > 0, I₁ ≥ 0, I₂ > 0}`.

## Implementation notes

For the two-host model at an interior equilibrium the Lyapunov function is
`V = g(S₁*, S₁) + g(S₂*, S₂) + g(I*, I)`, with the Volterra function
`g(a, x) = x - a - a log (x / a)` and `V̇ = -m₁ (N - N*)²`. The invariance step is done along
each trajectory: `N → N*` from the dissipation of `V`; Barbălat's lemma gives `N' → 0`, so
`Q = (β₁ S₁ + β₂ S₂) I* - (β₁ S₁* + β₂ S₂*) I → 0`, since `N' = Q - m₁ (N - N*) N`; and
Barbălat's lemma again gives `Q' → 0`, where
`Q' = -(I - I*) (I* (β₁² S₁ + β₂² S₂) + (β₁ S₁* + β₂ S₂*)² I / I*) + o(1)`, so `I → I*`, and
then `S₁ → S₁*`, `S₂ → S₂*` as `β₁ ≠ β₂` (`βᵢ = β(x₁ᵢ - x₂)`).

At the mutant-only equilibria the Lyapunov functions are `V = S₁ + g(S*, S₂) + g(I*, I)` and
`V = g(S*, S) + I₁ + g(I*, I₂)`, with `V̇ = f̂ S₁ - m₁ (N - N*)²` and
`V̇ = f̂ I₁ - m₁ (N - N*)²`, where `f̂ < 0` is the invasion fitness of the resident in the
mutant's community; the resident strain dies out, `N → N*`, `N' → 0`, and a linear identity
for `N'` gives the rest. A nearby mutant that invades has `f̂ < 0` by
`Domains.Biology.Ecology.SingularStrategyClassification.mul_neg_of_fitnessGradient_ne_zero`.

## References

* Y. Yang, C. Ma and J. Zu, *Coevolutionary dynamics of host-pathogen interaction with
  density-dependent mortality*, J. Math. Biol. 85 (2022), article 15, models (19), (27), (35)
  and (37), Propositions 2 and 3. <https://doi.org/10.1007/s00285-022-01782-8>
-/

open Filter Set Real
open scoped Topology

namespace Domains.Biology.Ecology.HostPathogenCoevolution

open MathlibExt.Biology.Epidemiology.SEIRVital (volterra volterra_nonneg volterra_eq_zero_iff
  hasDerivAt_volterra le_of_volterra_le le_two_mul_of_volterra_le sq_le_volterra)

/-! ### Calculus helpers -/

-- A continuous function is bounded on a box `[0, B]³`.
private theorem exists_bound_on_box {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) (B : ℝ) :
    ∃ C, ∀ x ∈ Icc 0 B ×ˢ (Icc 0 B ×ˢ Icc 0 B), |F x| ≤ C := by
  have hK : IsCompact (Icc 0 B ×ˢ (Icc 0 B ×ˢ Icc 0 B)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩

-- A `C¹` function of a state that stays in a box `[0, B]³`, with derivatives bounded by `K`, is
-- Lipschitz in time on `[0, ∞)`.
private theorem exists_lipschitzOnWith_comp {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {B K : ℝ} (hK : 0 ≤ K) {u v w u' v' w' : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t) (hv : ∀ t, 0 ≤ t → HasDerivAt v (v' t) t)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (w' t) t)
    (hd : ∀ t, 0 ≤ t → |u' t| ≤ K ∧ |v' t| ≤ K ∧ |w' t| ≤ K)
    (hbox : ∀ t, 0 ≤ t → (u t, v t, w t) ∈ Icc 0 B ×ˢ (Icc 0 B ×ˢ Icc 0 B)) :
    ∃ K', LipschitzOnWith K' (fun t => F (u t, v t, w t)) (Ici 0) := by
  have hγ : LipschitzOnWith (Real.toNNReal K) (fun t => (u t, v t, w t)) (Ici 0) :=
    (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => ((hu t ht).prodMk ((hv t ht).prodMk (hw t ht))).hasDerivWithinAt)
      fun t ht => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK, Prod.norm_def,
          Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (hd t ht).1 (max_le (hd t ht).2.1 (hd t ht).2.2)
  obtain ⟨K₁, hK₁⟩ := hF.contDiffOn.exists_lipschitzOnWith
    (s := Icc 0 B ×ˢ (Icc 0 B ×ˢ Icc 0 B)) one_ne_zero
    ((convex_Icc 0 B).prod ((convex_Icc 0 B).prod (convex_Icc 0 B)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  exact ⟨K₁ * Real.toNNReal K, hK₁.comp hγ fun t ht => hbox t ht⟩

/-! ### The two-host system with numerical rates -/

section Rates

variable {b₁ b₂ β₁ β₂ α m₀ m₁ : ℝ}

-- Solutions of the two-host system with rates `b₁, b₂, β₁, β₂, α` and mortality
-- `m(N) = m₀ + m₁ N`, written with per-capita growth rates.
private structure IsSol (b₁ b₂ β₁ β₂ α m₀ m₁ : ℝ) (S₁ S₂ I : ℝ → ℝ) : Prop where
  host₁ : ∀ t, 0 ≤ t →
    HasDerivAt S₁ (S₁ t * (b₁ - β₁ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) t
  host₂ : ∀ t, 0 ≤ t →
    HasDerivAt S₂ (S₂ t * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) t
  infected : ∀ t, 0 ≤ t →
    HasDerivAt I (I t * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) t

namespace IsSol

variable {S₁ S₂ I : ℝ → ℝ}

private theorem cont₁ (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) : ContinuousOn S₁ (Ici 0) :=
  fun t ht => (h.host₁ t ht).continuousAt.continuousWithinAt

private theorem cont₂ (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) : ContinuousOn S₂ (Ici 0) :=
  fun t ht => (h.host₂ t ht).continuousAt.continuousWithinAt

private theorem cont₃ (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) : ContinuousOn I (Ici 0) :=
  fun t ht => (h.infected t ht).continuousAt.continuousWithinAt

-- Each density solves a scalar linear equation with a continuous coefficient, so it keeps the
-- sign of its initial value.
private theorem pos_of_linear {d g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivAt d (d t * g t) t) (h0 : 0 < d 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < d t :=
  MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul hg
    (fun t ht => (hd t ht).hasDerivWithinAt.congr_deriv (mul_comm _ _)) h0 ht

private theorem nonneg_of_linear {d g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivAt d (d t * g t) t) (h0 : 0 ≤ d 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ d t := by
  rcases h0.lt_or_eq with h0 | h0
  · exact (pos_of_linear hg hd h0 ht).le
  · have := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Ici hg
      (fun t ht => (hd t ht).congr_deriv (mul_comm _ _)) (self_mem_Ici) h0.symm t ht
    rw [this]

private theorem rate_cont (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) :
    ContinuousOn (fun t => m₀ + m₁ * (S₁ t + S₂ t + I t)) (Ici 0) :=
  continuousOn_const.add (continuousOn_const.mul ((h.cont₁.add h.cont₂).add h.cont₃))

private theorem S₁_nonneg (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) (h0 : 0 ≤ S₁ 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ S₁ t :=
  nonneg_of_linear ((continuousOn_const.sub (continuousOn_const.mul h.cont₃)).sub h.rate_cont)
    h.host₁ h0 ht

private theorem S₁_pos (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) (h0 : 0 < S₁ 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < S₁ t :=
  pos_of_linear ((continuousOn_const.sub (continuousOn_const.mul h.cont₃)).sub h.rate_cont)
    h.host₁ h0 ht

private theorem S₂_pos (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) (h0 : 0 < S₂ 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < S₂ t :=
  pos_of_linear ((continuousOn_const.sub (continuousOn_const.mul h.cont₃)).sub h.rate_cont)
    h.host₂ h0 ht

private theorem I_pos (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) (h0 : 0 < I 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < I t :=
  pos_of_linear ((((continuousOn_const.mul h.cont₁).add (continuousOn_const.mul h.cont₂)).sub
    continuousOn_const).sub h.rate_cont) h.infected h0 ht

end IsSol

/-! ### Convergence to an interior equilibrium -/

section Interior

variable {S₁ S₂ I : ℝ → ℝ} {a₁ a₂ c : ℝ}

-- The Lyapunov function `V = g(a₁, S₁) + g(a₂, S₂) + g(c, I)` at an interior equilibrium.
private noncomputable def lyapI (a₁ a₂ c : ℝ) (S₁ S₂ I : ℝ → ℝ) (t : ℝ) : ℝ :=
  volterra a₁ (S₁ t) + volterra a₂ (S₂ t) + volterra c (I t)

private theorem hasDerivAt_lyapI (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I)
    (e₁ : b₁ - β₁ * c - (m₀ + m₁ * (a₁ + a₂ + c)) = 0)
    (e₂ : b₂ - β₂ * c - (m₀ + m₁ * (a₁ + a₂ + c)) = 0)
    (e₃ : β₁ * a₁ + β₂ * a₂ - α - (m₀ + m₁ * (a₁ + a₂ + c)) = 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hc : c ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (h₁ : S₁ t ≠ 0) (h₂ : S₂ t ≠ 0) (h₃ : I t ≠ 0) :
    HasDerivAt (lyapI a₁ a₂ c S₁ S₂ I)
      (-(m₁ * (S₁ t + S₂ t + I t - (a₁ + a₂ + c)) ^ 2)) t := by
  have d₁ := (hasDerivAt_volterra ha₁ h₁).comp t (h.host₁ t ht)
  have d₂ := (hasDerivAt_volterra ha₂ h₂).comp t (h.host₂ t ht)
  have d₃ := (hasDerivAt_volterra hc h₃).comp t (h.infected t ht)
  refine ((d₁.add d₂).add d₃).congr_deriv ?_
  have k₁ : (1 - a₁ / S₁ t) * (S₁ t * (b₁ - β₁ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) =
      (S₁ t - a₁) * (b₁ - β₁ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t))) := by field_simp
  have k₂ : (1 - a₂ / S₂ t) * (S₂ t * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) =
      (S₂ t - a₂) * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t))) := by field_simp
  have k₃ : (1 - c / I t) *
      (I t * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) =
      (I t - c) * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t))) := by
    field_simp
  rw [k₁, k₂, k₃]
  linear_combination (S₁ t - a₁) * e₁ + (S₂ t - a₂) * e₂ + (I t - c) * e₃

variable (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) (hm₁ : 0 < m₁)
  (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
  (e₁ : b₁ - β₁ * c - (m₀ + m₁ * (a₁ + a₂ + c)) = 0)
  (e₂ : b₂ - β₂ * c - (m₀ + m₁ * (a₁ + a₂ + c)) = 0)
  (e₃ : β₁ * a₁ + β₂ * a₂ - α - (m₀ + m₁ * (a₁ + a₂ + c)) = 0)
  (hS₁0 : 0 < S₁ 0) (hS₂0 : 0 < S₂ 0) (hI0 : 0 < I 0)
include h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0

private theorem lyapI_antitoneOn : AntitoneOn (lyapI a₁ a₂ c S₁ S₂ I) (Ici 0) := by
  have hd : ∀ x, 0 ≤ x → HasDerivAt (lyapI a₁ a₂ c S₁ S₂ I)
      (-(m₁ * (S₁ x + S₂ x + I x - (a₁ + a₂ + c)) ^ 2)) x := fun x hx =>
    hasDerivAt_lyapI h e₁ e₂ e₃ ha₁.ne' ha₂.ne' hc.ne' hx (h.S₁_pos hS₁0 hx).ne'
      (h.S₂_pos hS₂0 hx).ne' (h.I_pos hI0 hx).ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x _ => ?_)
  have := sq_nonneg (S₁ x + S₂ x + I x - (a₁ + a₂ + c))
  nlinarith

-- The solution stays in a box `[0, B]³`, with `I` bounded below by a positive constant.
private theorem interior_box : ∃ B mI : ℝ, 0 < mI ∧ ∀ t, 0 ≤ t →
    (0 < S₁ t ∧ S₁ t ≤ B) ∧ (0 < S₂ t ∧ S₂ t ≤ B) ∧ (mI ≤ I t ∧ I t ≤ B) := by
  set V0 := lyapI a₁ a₂ c S₁ S₂ I 0
  refine ⟨2 * (V0 + a₁) + 2 * (V0 + a₂) + 2 * (V0 + c), c * exp (-(V0 + c) / c),
    by positivity, fun t ht => ?_⟩
  have hle := lyapI_antitoneOn h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0 (mem_Ici.2 le_rfl)
    (mem_Ici.2 ht) ht
  have p₁ := h.S₁_pos hS₁0 ht
  have p₂ := h.S₂_pos hS₂0 ht
  have p₃ := h.I_pos hI0 ht
  have v₁ := volterra_nonneg ha₁ p₁
  have v₂ := volterra_nonneg ha₂ p₂
  have v₃ := volterra_nonneg hc p₃
  have w₁ := volterra_nonneg ha₁ hS₁0
  have w₂ := volterra_nonneg ha₂ hS₂0
  have w₃ := volterra_nonneg hc hI0
  simp only [lyapI, V0] at hle ⊢
  have q₁ := le_two_mul_of_volterra_le ha₁ p₁ (C := volterra a₁ (S₁ 0) + volterra a₂ (S₂ 0) +
    volterra c (I 0)) (by linarith)
  have q₂ := le_two_mul_of_volterra_le ha₂ p₂ (C := volterra a₁ (S₁ 0) + volterra a₂ (S₂ 0) +
    volterra c (I 0)) (by linarith)
  have q₃ := le_two_mul_of_volterra_le hc p₃ (C := volterra a₁ (S₁ 0) + volterra a₂ (S₂ 0) +
    volterra c (I 0)) (by linarith)
  have q₄ := le_of_volterra_le hc p₃ (C := volterra a₁ (S₁ 0) + volterra a₂ (S₂ 0) +
    volterra c (I 0)) (by linarith)
  refine ⟨⟨p₁, by linarith⟩, ⟨p₂, by linarith⟩, ⟨q₄, by linarith⟩⟩

-- Bounds: the box, and bounds on the three derivatives.
private theorem interior_bounds : ∃ B mI K : ℝ, 0 < mI ∧ 0 ≤ K ∧ ∀ t, 0 ≤ t →
    (0 < S₁ t ∧ S₁ t ≤ B) ∧ (0 < S₂ t ∧ S₂ t ≤ B) ∧ (mI ≤ I t ∧ I t ≤ B) ∧
    |S₁ t * (b₁ - β₁ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))| ≤ K ∧
    |S₂ t * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))| ≤ K ∧
    |I t * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t)))| ≤ K := by
  obtain ⟨B, mI, hmI, hbox⟩ := interior_box h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  obtain ⟨C₁, hC₁⟩ := exists_bound_on_box (F := fun x : ℝ × ℝ × ℝ =>
    x.1 * (b₁ - β₁ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) (by fun_prop) B
  obtain ⟨C₂, hC₂⟩ := exists_bound_on_box (F := fun x : ℝ × ℝ × ℝ =>
    x.2.1 * (b₂ - β₂ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) (by fun_prop) B
  obtain ⟨C₃, hC₃⟩ := exists_bound_on_box (F := fun x : ℝ × ℝ × ℝ =>
    x.2.2 * (β₁ * x.1 + β₂ * x.2.1 - α - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) (by fun_prop) B
  refine ⟨B, mI, max (max (max C₁ C₂) C₃) 0, hmI, le_max_right _ _, fun t ht => ?_⟩
  obtain ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩, ⟨p₃, q₃⟩⟩ := hbox t ht
  have hmem : (S₁ t, S₂ t, I t) ∈ Icc 0 B ×ˢ (Icc 0 B ×ˢ Icc 0 B) :=
    ⟨⟨p₁.le, q₁⟩, ⟨p₂.le, q₂⟩, ⟨hmI.le.trans p₃, q₃⟩⟩
  refine ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩, ⟨p₃, q₃⟩, ?_, ?_, ?_⟩
  · exact (hC₁ _ hmem).trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  · exact (hC₂ _ hmem).trans (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  · exact (hC₃ _ hmem).trans (le_max_of_le_left (le_max_right _ _))

-- The total density converges: `N → N*`.
private theorem interior_tendsto_total :
    Tendsto (fun t => S₁ t + S₂ t + I t) atTop (𝓝 (a₁ + a₂ + c)) := by
  obtain ⟨B, mI, K, hmI, hK, hb⟩ := interior_bounds h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  have hWanti := lyapI_antitoneOn h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  have hWd : ∀ t, 0 ≤ t → HasDerivAt (lyapI a₁ a₂ c S₁ S₂ I)
      (-(m₁ * (S₁ t + S₂ t + I t - (a₁ + a₂ + c)) ^ 2)) t := fun t ht =>
    hasDerivAt_lyapI h e₁ e₂ e₃ ha₁.ne' ha₂.ne' hc.ne' ht (hb t ht).1.1.ne'
      (hb t ht).2.1.1.ne' (hmI.trans_le (hb t ht).2.2.1.1).ne'
  have hlim : Tendsto (fun t => |S₁ t + S₂ t + I t - (a₁ + a₂ + c)|) atTop (𝓝 0) := by
    refine MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation
      (W := lyapI a₁ a₂ c S₁ S₂ I) (t₀ := 0) (M := K + K + K) (m := 0) hWanti
      (fun t ht => add_nonneg (add_nonneg (volterra_nonneg ha₁ (hb t ht).1.1)
        (volterra_nonneg ha₂ (hb t ht).2.1.1)) (volterra_nonneg hc
          (hmI.trans_le (hb t ht).2.2.1.1))) (fun t _ => abs_nonneg _) ?_ ?_
    · intro s t hs hst
      have h1 := MathlibExt.Analysis.ODE.BarrierDissipation.norm_sub_le_of_deriv
        (M := K + K + K) (fun τ hτ => (((h.host₁ τ hτ).add (h.host₂ τ hτ)).add
          (h.infected τ hτ)).hasDerivWithinAt) (fun τ hτ => (abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add (hb τ hτ).2.2.2.1
              (hb τ hτ).2.2.2.2.1)) (hb τ hτ).2.2.2.2.2)) hs hst
      simp only [Pi.add_apply, Real.norm_eq_abs] at h1
      have h2 := abs_sub_abs_le_abs_sub (S₁ t + S₂ t + I t - (a₁ + a₂ + c))
        (S₁ s + S₂ s + I s - (a₁ + a₂ + c))
      have h3 : S₁ t + S₂ t + I t - (a₁ + a₂ + c) - (S₁ s + S₂ s + I s - (a₁ + a₂ + c)) =
          S₁ t + S₂ t + I t - (S₁ s + S₂ s + I s) := by ring
      rw [h3] at h2
      linarith
    · intro ε hε
      refine ⟨m₁ * ε ^ 2, by positivity, fun s t hs hst hge => ?_⟩
      refine MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le hs hst
        (fun τ hτ => (hWd τ hτ).hasDerivWithinAt) (fun τ hτ => ?_)
      have h2 : ε ^ 2 ≤ (S₁ τ + S₂ τ + I τ - (a₁ + a₂ + c)) ^ 2 := by
        rw [← sq_abs (S₁ τ + S₂ τ + I τ - (a₁ + a₂ + c))]
        exact pow_le_pow_left₀ hε.le (hge τ hτ) 2
      nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using hlim

-- The state stays in a box, and `I` stays above a positive constant.
private theorem interior_state : ∃ B mI : ℝ, 0 < mI ∧
    ∀ t, 0 ≤ t → (S₁ t, S₂ t, I t) ∈ Icc 0 B ×ˢ (Icc 0 B ×ˢ Icc 0 B) ∧ mI ≤ I t := by
  obtain ⟨B, mI, K, hmI, hK, hb⟩ := interior_bounds h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  exact ⟨B, mI, hmI, fun t ht => ⟨⟨⟨(hb t ht).1.1.le, (hb t ht).1.2⟩,
    ⟨(hb t ht).2.1.1.le, (hb t ht).2.1.2⟩, ⟨hmI.le.trans (hb t ht).2.2.1.1,
      (hb t ht).2.2.1.2⟩⟩, (hb t ht).2.2.1.1⟩⟩

-- `N' → 0` (Barbălat's lemma).
private theorem interior_tendsto_rate : Tendsto (fun t =>
    S₁ t * (b₁ - β₁ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t))) +
      S₂ t * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t))) +
      I t * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) atTop (𝓝 0) := by
  obtain ⟨B, mI, K, hmI, hK, hb⟩ := interior_bounds h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  obtain ⟨K', hlip⟩ := exists_lipschitzOnWith_comp (F := fun x : ℝ × ℝ × ℝ =>
    x.1 * (b₁ - β₁ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))) +
      x.2.1 * (b₂ - β₂ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))) +
      x.2.2 * (β₁ * x.1 + β₂ * x.2.1 - α - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))))
    (by fun_prop) hK h.host₁ h.host₂ h.infected
    (fun t ht => ⟨(hb t ht).2.2.2.1, (hb t ht).2.2.2.2.1, (hb t ht).2.2.2.2.2⟩)
    (fun t ht => ⟨⟨(hb t ht).1.1.le, (hb t ht).1.2⟩, ⟨(hb t ht).2.1.1.le, (hb t ht).2.1.2⟩,
      ⟨hmI.le.trans (hb t ht).2.2.1.1, (hb t ht).2.2.1.2⟩⟩)
  exact MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith
    (interior_tendsto_total h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0)
    (fun t ht => ((h.host₁ t ht).add (h.host₂ t ht)).add (h.infected t ht)) hlip

-- `Q = (β₁ S₁ + β₂ S₂) I* - (β₁ S₁* + β₂ S₂*) I → 0`, since `N' = Q - m₁ (N - N*) N`.
private theorem interior_tendsto_Q : Tendsto (fun t =>
    (β₁ * S₁ t + β₂ * S₂ t) * c - I t * (β₁ * a₁ + β₂ * a₂)) atTop (𝓝 0) := by
  have hN := interior_tendsto_total h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  have hR := interior_tendsto_rate h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  have h1 := hR.add (((hN.sub_const (a₁ + a₂ + c)).const_mul m₁).mul hN)
  simp only [sub_self, mul_zero, zero_mul, add_zero] at h1
  refine h1.congr fun t => ?_
  linear_combination S₁ t * e₁ + S₂ t * e₂ + I t * e₃

-- `Q' → 0` (Barbălat's lemma again).
private theorem interior_tendsto_Q' : Tendsto (fun t =>
    (β₁ * (S₁ t * (b₁ - β₁ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) +
        β₂ * (S₂ t * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t))))) * c -
      I t * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t))) *
        (β₁ * a₁ + β₂ * a₂)) atTop (𝓝 0) := by
  obtain ⟨B, mI, K, hmI, hK, hb⟩ := interior_bounds h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  obtain ⟨K', hlip⟩ := exists_lipschitzOnWith_comp (F := fun x : ℝ × ℝ × ℝ =>
    (β₁ * (x.1 * (b₁ - β₁ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) +
        β₂ * (x.2.1 * (b₂ - β₂ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))))) * c -
      x.2.2 * (β₁ * x.1 + β₂ * x.2.1 - α - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))) *
        (β₁ * a₁ + β₂ * a₂))
    (by fun_prop) hK h.host₁ h.host₂ h.infected
    (fun t ht => ⟨(hb t ht).2.2.2.1, (hb t ht).2.2.2.2.1, (hb t ht).2.2.2.2.2⟩)
    (fun t ht => ⟨⟨(hb t ht).1.1.le, (hb t ht).1.2⟩, ⟨(hb t ht).2.1.1.le, (hb t ht).2.1.2⟩,
      ⟨hmI.le.trans (hb t ht).2.2.1.1, (hb t ht).2.2.1.2⟩⟩)
  refine MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith
    (interior_tendsto_Q h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0) (fun t ht => ?_) hlip
  exact (((((h.host₁ t ht).const_mul β₁).add ((h.host₂ t ht).const_mul β₂)).mul_const c).sub
    ((h.infected t ht).mul_const (β₁ * a₁ + β₂ * a₂)))

-- `I → I*`: `(I - I*) W = R - I* Q'` with `W ≥ (β₁ S₁* + β₂ S₂*)² min I > 0` and `R → 0`.
private theorem interior_tendsto_I (hP : β₁ * a₁ + β₂ * a₂ ≠ 0) :
    Tendsto I atTop (𝓝 c) := by
  obtain ⟨B, mI, hmI, hK⟩ := interior_state h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  have hN := interior_tendsto_total h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  have hQ := interior_tendsto_Q h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  have hQ' := interior_tendsto_Q' h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  set Ps := β₁ * a₁ + β₂ * a₂ with hPs
  have hPs2 : 0 < Ps ^ 2 := by positivity
  have hw : 0 < Ps ^ 2 * mI := by positivity
  set N : ℝ → ℝ := fun t => S₁ t + S₂ t + I t
  set Q : ℝ → ℝ := fun t => (β₁ * S₁ t + β₂ * S₂ t) * c - I t * Ps
  set Q' : ℝ → ℝ := fun t =>
    (β₁ * (S₁ t * (b₁ - β₁ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) +
        β₂ * (S₂ t * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t))))) * c -
      I t * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t))) * Ps
  set C := c ^ 2 * m₁ * ((|β₁| + |β₂|) * B) + c * B * |Ps| * m₁ with hC
  -- the bound on `|I - I*|`
  have hbound : ∀ t, 0 ≤ t → |I t - c| ≤
      (C * |N t - (a₁ + a₂ + c)| + B * |Ps| * |Q t| + c * |Q' t|) / (Ps ^ 2 * mI) := by
    intro t ht
    obtain ⟨⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩, ⟨p₃, q₃⟩⟩, hmIt⟩ := hK t ht
    set W := c ^ 2 * (β₁ ^ 2 * S₁ t + β₂ ^ 2 * S₂ t) + Ps ^ 2 * I t
    set R := -(c ^ 2 * m₁ * (N t - (a₁ + a₂ + c)) * (β₁ * S₁ t + β₂ * S₂ t)) -
      I t * Ps * Q t + c * I t * Ps * m₁ * (N t - (a₁ + a₂ + c))
    have hWge : Ps ^ 2 * mI ≤ W := by
      have : 0 ≤ c ^ 2 * (β₁ ^ 2 * S₁ t + β₂ ^ 2 * S₂ t) := by positivity
      have : Ps ^ 2 * mI ≤ Ps ^ 2 * I t := mul_le_mul_of_nonneg_left hmIt hPs2.le
      linarith
    have hid : (I t - c) * W = R - c * Q' t := by
      simp only [W, R, N, Q, Q']
      linear_combination c * (c * β₁ * S₁ t * e₁ + c * β₂ * S₂ t * e₂ - I t * Ps * e₃)
    have hRb : |R| ≤ C * |N t - (a₁ + a₂ + c)| + B * |Ps| * |Q t| := by
      have hPb : |β₁ * S₁ t + β₂ * S₂ t| ≤ (|β₁| + |β₂|) * B := by
        calc |β₁ * S₁ t + β₂ * S₂ t| ≤ |β₁| * S₁ t + |β₂| * S₂ t := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg p₁, abs_of_nonneg p₂]
          _ ≤ |β₁| * B + |β₂| * B := by gcongr
          _ = (|β₁| + |β₂|) * B := by ring
      have hIabs : |I t| ≤ B := by rw [abs_of_nonneg p₃]; exact q₃
      calc |R| ≤ |c ^ 2 * m₁ * (N t - (a₁ + a₂ + c)) * (β₁ * S₁ t + β₂ * S₂ t)| +
            |I t * Ps * Q t| + |c * I t * Ps * m₁ * (N t - (a₁ + a₂ + c))| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            refine (abs_sub _ _).trans ?_
            rw [abs_neg]
        _ = c ^ 2 * m₁ * |N t - (a₁ + a₂ + c)| * |β₁ * S₁ t + β₂ * S₂ t| +
            |I t| * |Ps| * |Q t| + c * |I t| * |Ps| * m₁ * |N t - (a₁ + a₂ + c)| := by
            simp only [abs_mul, abs_pow, abs_of_pos hc, abs_of_pos hm₁]
        _ ≤ c ^ 2 * m₁ * |N t - (a₁ + a₂ + c)| * ((|β₁| + |β₂|) * B) +
            B * |Ps| * |Q t| + c * B * |Ps| * m₁ * |N t - (a₁ + a₂ + c)| := by
            gcongr
        _ = C * |N t - (a₁ + a₂ + c)| + B * |Ps| * |Q t| := by rw [hC]; ring
    have hWpos : 0 < W := hw.trans_le hWge
    rw [le_div_iff₀ hw]
    calc |I t - c| * (Ps ^ 2 * mI) ≤ |I t - c| * W :=
          mul_le_mul_of_nonneg_left hWge (abs_nonneg _)
      _ = |R - c * Q' t| := by rw [← abs_of_pos hWpos, ← abs_mul, hid]
      _ ≤ |R| + c * |Q' t| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos hc]
      _ ≤ C * |N t - (a₁ + a₂ + c)| + B * |Ps| * |Q t| + c * |Q' t| := by linarith
  have hlim : Tendsto (fun t => (C * |N t - (a₁ + a₂ + c)| + B * |Ps| * |Q t| +
      c * |Q' t|) / (Ps ^ 2 * mI)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => |N t - (a₁ + a₂ + c)|) atTop (𝓝 0) := by
      have := (hN.sub_const (a₁ + a₂ + c)).abs
      simpa only [sub_self, abs_zero] using this
    have h2 := (((h1.const_mul C).add (hQ.abs.const_mul (B * |Ps|))).add
      (hQ'.abs.const_mul c)).div_const (Ps ^ 2 * mI)
    simpa only [abs_zero, mul_zero, add_zero, zero_div] using h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  exact hbound t ht

-- `S₁ → S₁*` and `S₂ → S₂*`, from `I → I*`, `Q → 0`, `N → N*` and `β₁ ≠ β₂`.
private theorem interior_tendsto (hP : β₁ * a₁ + β₂ * a₂ ≠ 0) (hβ : β₁ ≠ β₂) :
    Tendsto (fun t => (S₁ t, S₂ t, I t)) atTop (𝓝 (a₁, a₂, c)) := by
  have hN := interior_tendsto_total h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  have hQ := interior_tendsto_Q h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0
  have hI := interior_tendsto_I h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0 hP
  have hβ' : β₁ - β₂ ≠ 0 := sub_ne_zero.2 hβ
  -- `β₁ S₁ + β₂ S₂ = (Q + (β₁ S₁* + β₂ S₂*) I) / I*`
  have hP' : Tendsto (fun t => β₁ * S₁ t + β₂ * S₂ t) atTop (𝓝 (β₁ * a₁ + β₂ * a₂)) := by
    have h1 := (hQ.add (hI.const_mul (β₁ * a₁ + β₂ * a₂))).div_const c
    rw [zero_add, show (β₁ * a₁ + β₂ * a₂) * c / c = β₁ * a₁ + β₂ * a₂ by
      field_simp] at h1
    refine h1.congr fun t => ?_
    field_simp
    ring
  have hsum : Tendsto (fun t => S₁ t + S₂ t) atTop (𝓝 (a₁ + a₂)) := by
    have h1 := hN.sub hI
    rw [show a₁ + a₂ + c - c = a₁ + a₂ by ring] at h1
    exact h1.congr fun t => by ring
  have hS₁ : Tendsto S₁ atTop (𝓝 a₁) := by
    have h1 := (hP'.sub (hsum.const_mul β₂)).div_const (β₁ - β₂)
    rw [show (β₁ * a₁ + β₂ * a₂ - β₂ * (a₁ + a₂)) / (β₁ - β₂) = a₁ by field_simp; ring] at h1
    refine h1.congr fun t => ?_
    field_simp
    ring
  have hS₂ : Tendsto S₂ atTop (𝓝 a₂) := by
    have h1 := hsum.sub hS₁
    rw [show a₁ + a₂ - a₁ = a₂ by ring] at h1
    exact h1.congr fun t => by ring
  exact hS₁.prodMk_nhds (hS₂.prodMk_nhds hI)

end Interior

-- From `(x - a)² ≤ 2 M g(a, x)`, `g(a, x) ≤ V < η` and `2 M η ≤ ε² / 2`: `|x - a| < ε`.
private theorem abs_sub_lt_of_volterra {a x M V η ε : ℝ} (ha : 0 < a) (hx : 0 < x)
    (haM : a ≤ M) (hxM : x ≤ M) (hV : volterra a x ≤ V) (hVη : V < η) (hε : 0 < ε)
    (hηM : 2 * M * η ≤ ε ^ 2 / 2) : |x - a| < ε := by
  have h1 := sq_le_volterra ha hx haM hxM
  have hM : 0 ≤ 2 * M := by linarith
  have h2 : 2 * M * volterra a x ≤ 2 * M * η :=
    mul_le_mul_of_nonneg_left (hV.trans hVη.le) hM
  have h3 : (x - a) ^ 2 < ε ^ 2 := by
    have : 0 < ε ^ 2 := by positivity
    linarith
  exact abs_lt.2 (abs_lt_of_sq_lt_sq' h3 hε.le)

-- Lyapunov stability of an interior equilibrium relative to the open positive orthant.
private theorem interior_lyapunovStable {a₁ a₂ c : ℝ} (hm₁ : 0 < m₁) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hc : 0 < c)
    (e₁ : b₁ - β₁ * c - (m₀ + m₁ * (a₁ + a₂ + c)) = 0)
    (e₂ : b₂ - β₂ * c - (m₀ + m₁ * (a₁ + a₂ + c)) = 0)
    (e₃ : β₁ * a₁ + β₂ * a₂ - α - (m₀ + m₁ * (a₁ + a₂ + c)) = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ S₁ S₂ I : ℝ → ℝ, IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I →
      0 < S₁ 0 → 0 < S₂ 0 → 0 < I 0 → dist (S₁ 0, S₂ 0, I 0) (a₁, a₂, c) < δ →
      ∀ t, 0 ≤ t → dist (S₁ t, S₂ t, I t) (a₁, a₂, c) < ε := by
  intro ε hε
  have hcont : ∀ {a : ℝ}, 0 < a → ContinuousAt (volterra a) a := fun {a} ha => by
    unfold volterra
    fun_prop (disch := positivity)
  have hMpos : 0 < 2 * (1 + a₁ + a₂ + c) := by positivity
  obtain ⟨η, hηpos, hη1, hηM⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      2 * (2 * (1 + a₁ + a₂ + c)) * η ≤ ε ^ 2 / 2 := by
    refine ⟨min 1 (ε ^ 2 / (4 * (2 * (1 + a₁ + a₂ + c)))), lt_min one_pos (by positivity),
      min_le_left _ _, ?_⟩
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (ε ^ 2 / (4 * (2 * (1 + a₁ + a₂ + c)))))
      (by positivity : (0 : ℝ) ≤ 2 * (2 * (1 + a₁ + a₂ + c)))
    have e : 2 * (2 * (1 + a₁ + a₂ + c)) * (ε ^ 2 / (4 * (2 * (1 + a₁ + a₂ + c)))) =
        ε ^ 2 / 2 := by field_simp; ring
    linarith
  obtain ⟨δ₁, hδ₁, k₁⟩ := Metric.continuousAt_iff.1 (hcont ha₁) (η / 3)
    (by positivity)
  obtain ⟨δ₂, hδ₂, k₂⟩ := Metric.continuousAt_iff.1 (hcont ha₂) (η / 3)
    (by positivity)
  obtain ⟨δ₃, hδ₃, k₃⟩ := Metric.continuousAt_iff.1 (hcont hc) (η / 3)
    (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun S₁ S₂ I h hS₁0 hS₂0 hI0 hd t ht => ?_⟩
  simp only [Prod.dist_eq, max_lt_iff] at hd
  obtain ⟨d₁, d₂, d₃⟩ := hd
  have u₁ := k₁ (d₁.trans_le (min_le_left _ _))
  have u₂ := k₂ (d₂.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have u₃ := k₃ (d₃.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [(volterra_eq_zero_iff ha₁ ha₁).2 rfl, Real.dist_eq, sub_zero] at u₁
  rw [(volterra_eq_zero_iff ha₂ ha₂).2 rfl, Real.dist_eq, sub_zero] at u₂
  rw [(volterra_eq_zero_iff hc hc).2 rfl, Real.dist_eq, sub_zero] at u₃
  have hV0 : volterra a₁ (S₁ 0) + volterra a₂ (S₂ 0) + volterra c (I 0) < η := by
    have := le_abs_self (volterra a₁ (S₁ 0))
    have := le_abs_self (volterra a₂ (S₂ 0))
    have := le_abs_self (volterra c (I 0))
    linarith
  have hle := lyapI_antitoneOn h hm₁ ha₁ ha₂ hc e₁ e₂ e₃ hS₁0 hS₂0 hI0 (mem_Ici.2 le_rfl)
    (mem_Ici.2 ht) ht
  simp only [lyapI] at hle
  have p₁ := h.S₁_pos hS₁0 ht
  have p₂ := h.S₂_pos hS₂0 ht
  have p₃ := h.I_pos hI0 ht
  have w₁ := volterra_nonneg ha₁ p₁
  have w₂ := volterra_nonneg ha₂ p₂
  have w₃ := volterra_nonneg hc p₃
  have z₁ : volterra a₁ (S₁ t) ≤ volterra a₁ (S₁ 0) + volterra a₂ (S₂ 0) + volterra c (I 0) := by
    linarith
  have z₂ : volterra a₂ (S₂ t) ≤ volterra a₁ (S₁ 0) + volterra a₂ (S₂ 0) + volterra c (I 0) := by
    linarith
  have z₃ : volterra c (I t) ≤ volterra a₁ (S₁ 0) + volterra a₂ (S₂ 0) + volterra c (I 0) := by
    linarith
  have q₁ : S₁ t ≤ 2 * (1 + a₁ + a₂ + c) := by
    have := le_two_mul_of_volterra_le ha₁ p₁ (C := 1) (by linarith); linarith
  have q₂ : S₂ t ≤ 2 * (1 + a₁ + a₂ + c) := by
    have := le_two_mul_of_volterra_le ha₂ p₂ (C := 1) (by linarith); linarith
  have q₃ : I t ≤ 2 * (1 + a₁ + a₂ + c) := by
    have := le_two_mul_of_volterra_le hc p₃ (C := 1) (by linarith); linarith
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨abs_sub_lt_of_volterra ha₁ p₁ (by linarith) q₁ z₁ hV0 hε hηM,
    abs_sub_lt_of_volterra ha₂ p₂ (by linarith) q₂ z₂ hV0 hε hηM,
    abs_sub_lt_of_volterra hc p₃ (by linarith) q₃ z₃ hV0 hε hηM⟩

/-! ### Convergence to the equilibrium without the first strain -/

section Boundary

variable {S₁ S₂ I : ℝ → ℝ} {a₂ c : ℝ}

-- The Lyapunov function `V = S₁ + g(a₂, S₂) + g(c, I)` at the equilibrium `(0, a₂, c)`.
private noncomputable def lyapB (a₂ c : ℝ) (S₁ S₂ I : ℝ → ℝ) (t : ℝ) : ℝ :=
  S₁ t + volterra a₂ (S₂ t) + volterra c (I t)

private theorem hasDerivAt_lyapB (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I)
    (e₂ : b₂ - β₂ * c - (m₀ + m₁ * (a₂ + c)) = 0)
    (e₃ : β₂ * a₂ - α - (m₀ + m₁ * (a₂ + c)) = 0)
    (ha₂ : a₂ ≠ 0) (hc : c ≠ 0) {t : ℝ} (ht : 0 ≤ t) (h₂ : S₂ t ≠ 0) (h₃ : I t ≠ 0) :
    HasDerivAt (lyapB a₂ c S₁ S₂ I)
      ((b₁ - β₁ * c - (m₀ + m₁ * (a₂ + c))) * S₁ t -
        m₁ * (S₁ t + S₂ t + I t - (a₂ + c)) ^ 2) t := by
  have d₂ := (hasDerivAt_volterra ha₂ h₂).comp t (h.host₂ t ht)
  have d₃ := (hasDerivAt_volterra hc h₃).comp t (h.infected t ht)
  refine (((h.host₁ t ht).add d₂).add d₃).congr_deriv ?_
  have k₂ : (1 - a₂ / S₂ t) * (S₂ t * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) =
      (S₂ t - a₂) * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t))) := by field_simp
  have k₃ : (1 - c / I t) *
      (I t * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t)))) =
      (I t - c) * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t))) := by
    field_simp
  rw [k₂, k₃]
  linear_combination (S₂ t - a₂) * e₂ + (I t - c) * e₃

variable (h : IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I) (hm₁ : 0 < m₁)
  (ha₂ : 0 < a₂) (hc : 0 < c)
  (e₂ : b₂ - β₂ * c - (m₀ + m₁ * (a₂ + c)) = 0)
  (e₃ : β₂ * a₂ - α - (m₀ + m₁ * (a₂ + c)) = 0)
  (hf : b₁ - β₁ * c - (m₀ + m₁ * (a₂ + c)) < 0)
  (hS₁0 : 0 ≤ S₁ 0) (hS₂0 : 0 < S₂ 0) (hI0 : 0 < I 0)
include h hm₁ ha₂ hc e₂ e₃ hf hS₁0 hS₂0 hI0

omit hm₁ hf hS₁0 in
private theorem lyapB_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (lyapB a₂ c S₁ S₂ I)
      ((b₁ - β₁ * c - (m₀ + m₁ * (a₂ + c))) * S₁ t -
        m₁ * (S₁ t + S₂ t + I t - (a₂ + c)) ^ 2) t :=
  hasDerivAt_lyapB h e₂ e₃ ha₂.ne' hc.ne' ht (h.S₂_pos hS₂0 ht).ne' (h.I_pos hI0 ht).ne'

private theorem lyapB_antitoneOn : AntitoneOn (lyapB a₂ c S₁ S₂ I) (Ici 0) := by
  have hd := fun x (hx : 0 ≤ x) =>
    lyapB_hasDerivAt h ha₂ hc e₂ e₃ hS₂0 hI0 hx
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
  have h1 := h.S₁_nonneg hS₁0 (interior_subset hx)
  have := sq_nonneg (S₁ x + S₂ x + I x - (a₂ + c))
  have : (b₁ - β₁ * c - (m₀ + m₁ * (a₂ + c))) * S₁ x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hf.le h1
  nlinarith

private theorem boundary_bounds : ∃ B K : ℝ, 0 ≤ K ∧ ∀ t, 0 ≤ t →
    (0 ≤ S₁ t ∧ S₁ t ≤ B) ∧ (0 < S₂ t ∧ S₂ t ≤ B) ∧ (0 < I t ∧ I t ≤ B) ∧
    |S₁ t * (b₁ - β₁ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))| ≤ K ∧
    |S₂ t * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t)))| ≤ K ∧
    |I t * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t)))| ≤ K := by
  set V0 := lyapB a₂ c S₁ S₂ I 0
  set B := V0 + 2 * (V0 + a₂) + 2 * (V0 + c)
  obtain ⟨C₁, hC₁⟩ := exists_bound_on_box (F := fun x : ℝ × ℝ × ℝ =>
    x.1 * (b₁ - β₁ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) (by fun_prop) B
  obtain ⟨C₂, hC₂⟩ := exists_bound_on_box (F := fun x : ℝ × ℝ × ℝ =>
    x.2.1 * (b₂ - β₂ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) (by fun_prop) B
  obtain ⟨C₃, hC₃⟩ := exists_bound_on_box (F := fun x : ℝ × ℝ × ℝ =>
    x.2.2 * (β₁ * x.1 + β₂ * x.2.1 - α - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) (by fun_prop) B
  refine ⟨B, max (max (max C₁ C₂) C₃) 0, le_max_right _ _, fun t ht => ?_⟩
  have hle := lyapB_antitoneOn h hm₁ ha₂ hc e₂ e₃ hf hS₁0 hS₂0 hI0 (mem_Ici.2 le_rfl)
    (mem_Ici.2 ht) ht
  have p₁ := h.S₁_nonneg hS₁0 ht
  have p₂ := h.S₂_pos hS₂0 ht
  have p₃ := h.I_pos hI0 ht
  have v₂ := volterra_nonneg ha₂ p₂
  have v₃ := volterra_nonneg hc p₃
  have w₂ := volterra_nonneg ha₂ hS₂0
  have w₃ := volterra_nonneg hc hI0
  simp only [lyapB, V0, B] at hle ⊢
  have q₂ := le_two_mul_of_volterra_le ha₂ p₂ (C := S₁ 0 + volterra a₂ (S₂ 0) +
    volterra c (I 0)) (by linarith)
  have q₃ := le_two_mul_of_volterra_le hc p₃ (C := S₁ 0 + volterra a₂ (S₂ 0) +
    volterra c (I 0)) (by linarith)
  have hS₁B : S₁ t ≤ S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) +
      2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + a₂) +
      2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + c) := by nlinarith
  have hS₂B : S₂ t ≤ S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) +
      2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + a₂) +
      2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + c) := by nlinarith
  have hIB : I t ≤ S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) +
      2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + a₂) +
      2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + c) := by nlinarith
  have hmem : (S₁ t, S₂ t, I t) ∈ Icc 0 (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) +
      2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + a₂) +
      2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + c)) ×ˢ
      (Icc 0 (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) +
        2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + a₂) +
        2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + c)) ×ˢ
      Icc 0 (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) +
        2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + a₂) +
        2 * (S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) + c))) :=
    ⟨⟨p₁, hS₁B⟩, ⟨p₂.le, hS₂B⟩, ⟨p₃.le, hIB⟩⟩
  refine ⟨⟨p₁, hS₁B⟩, ⟨p₂, hS₂B⟩, ⟨p₃, hIB⟩, ?_, ?_, ?_⟩
  · exact (hC₁ _ hmem).trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  · exact (hC₂ _ hmem).trans (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  · exact (hC₃ _ hmem).trans (le_max_of_le_left (le_max_right _ _))

-- The first strain dies out, `S₁ → 0`, and the total density converges, `N → N*`.
private theorem boundary_tendsto_S₁_total :
    Tendsto S₁ atTop (𝓝 0) ∧ Tendsto (fun t => S₁ t + S₂ t + I t) atTop (𝓝 (a₂ + c)) := by
  obtain ⟨B, K, hK, hb⟩ := boundary_bounds h hm₁ ha₂ hc e₂ e₃ hf hS₁0 hS₂0 hI0
  have hWanti := lyapB_antitoneOn h hm₁ ha₂ hc e₂ e₃ hf hS₁0 hS₂0 hI0
  have hWd := fun t (ht : 0 ≤ t) => lyapB_hasDerivAt h ha₂ hc e₂ e₃ hS₂0 hI0 ht
  have hW0 : ∀ t, 0 ≤ t → 0 ≤ lyapB a₂ c S₁ S₂ I t := fun t ht =>
    add_nonneg (add_nonneg (hb t ht).1.1 (volterra_nonneg ha₂ (hb t ht).2.1.1))
      (volterra_nonneg hc (hb t ht).2.2.1.1)
  set f := b₁ - β₁ * c - (m₀ + m₁ * (a₂ + c))
  constructor
  · have hlim : Tendsto S₁ atTop (𝓝 0) := by
      refine MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation
        (W := lyapB a₂ c S₁ S₂ I) (t₀ := 0) (M := K) (m := 0) hWanti hW0
        (fun t ht => (hb t ht).1.1) ?_ ?_
      · intro s t hs hst
        have h1 := MathlibExt.Analysis.ODE.BarrierDissipation.norm_sub_le_of_deriv (M := K)
          (fun τ hτ => (h.host₁ τ hτ).hasDerivWithinAt) (fun τ hτ => (hb τ hτ).2.2.2.1) hs hst
        rw [Real.norm_eq_abs] at h1
        linarith [le_abs_self (S₁ t - S₁ s)]
      · intro ε hε
        refine ⟨-f * ε, by nlinarith, fun s t hs hst hge => ?_⟩
        refine MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le hs hst
          (fun τ hτ => (hWd τ hτ).hasDerivWithinAt) (fun τ hτ => ?_)
        have h1 := hge τ hτ
        have := sq_nonneg (S₁ τ + S₂ τ + I τ - (a₂ + c))
        have : f * S₁ τ ≤ f * ε := mul_le_mul_of_nonpos_left h1 hf.le
        nlinarith
    exact hlim
  · have hlim : Tendsto (fun t => |S₁ t + S₂ t + I t - (a₂ + c)|) atTop (𝓝 0) := by
      refine MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation
        (W := lyapB a₂ c S₁ S₂ I) (t₀ := 0) (M := K + K + K) (m := 0) hWanti hW0
        (fun t _ => abs_nonneg _) ?_ ?_
      · intro s t hs hst
        have h1 := MathlibExt.Analysis.ODE.BarrierDissipation.norm_sub_le_of_deriv
          (M := K + K + K) (fun τ hτ => (((h.host₁ τ hτ).add (h.host₂ τ hτ)).add
            (h.infected τ hτ)).hasDerivWithinAt) (fun τ hτ => (abs_add_le _ _).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add (hb τ hτ).2.2.2.1
                (hb τ hτ).2.2.2.2.1)) (hb τ hτ).2.2.2.2.2)) hs hst
        simp only [Pi.add_apply, Real.norm_eq_abs] at h1
        have h2 := abs_sub_abs_le_abs_sub (S₁ t + S₂ t + I t - (a₂ + c))
          (S₁ s + S₂ s + I s - (a₂ + c))
        have h3 : S₁ t + S₂ t + I t - (a₂ + c) - (S₁ s + S₂ s + I s - (a₂ + c)) =
            S₁ t + S₂ t + I t - (S₁ s + S₂ s + I s) := by ring
        rw [h3] at h2
        linarith
      · intro ε hε
        refine ⟨m₁ * ε ^ 2, by positivity, fun s t hs hst hge => ?_⟩
        refine MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le hs hst
          (fun τ hτ => (hWd τ hτ).hasDerivWithinAt) (fun τ hτ => ?_)
        have h2 : ε ^ 2 ≤ (S₁ τ + S₂ τ + I τ - (a₂ + c)) ^ 2 := by
          rw [← sq_abs (S₁ τ + S₂ τ + I τ - (a₂ + c))]
          exact pow_le_pow_left₀ hε.le (hge τ hτ) 2
        have : f * S₁ τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hf.le (hb τ (hs.trans hτ.1)).1.1
        nlinarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hlim

-- Convergence to `(0, a₂, c)`: Barbălat's lemma gives `N' → 0`, and
-- `(b₂ + α) (S₂ - a₂) = N' - (b₁ + α) S₁ + (α + m₀ + m₁ (N + N*)) (N - N*)`.
private theorem boundary_tendsto (hβ₂ : β₂ ≠ 0) :
    Tendsto (fun t => (S₁ t, S₂ t, I t)) atTop (𝓝 (0, a₂, c)) := by
  obtain ⟨B, K, hK, hb⟩ := boundary_bounds h hm₁ ha₂ hc e₂ e₃ hf hS₁0 hS₂0 hI0
  obtain ⟨hS₁, hN⟩ := boundary_tendsto_S₁_total h hm₁ ha₂ hc e₂ e₃ hf hS₁0 hS₂0 hI0
  obtain ⟨K', hlip⟩ := exists_lipschitzOnWith_comp (F := fun x : ℝ × ℝ × ℝ =>
    x.1 * (b₁ - β₁ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))) +
      x.2.1 * (b₂ - β₂ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))) +
      x.2.2 * (β₁ * x.1 + β₂ * x.2.1 - α - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))))
    (B := B) (by fun_prop) hK h.host₁ h.host₂ h.infected
    (fun t ht => ⟨(hb t ht).2.2.2.1, (hb t ht).2.2.2.2.1, (hb t ht).2.2.2.2.2⟩)
    (fun t ht => ⟨⟨(hb t ht).1.1, (hb t ht).1.2⟩, ⟨(hb t ht).2.1.1.le, (hb t ht).2.1.2⟩,
      ⟨(hb t ht).2.2.1.1.le, (hb t ht).2.2.1.2⟩⟩)
  have hΦ := MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith hN
    (fun t ht => ((h.host₁ t ht).add (h.host₂ t ht)).add (h.infected t ht)) hlip
  have hbα : b₂ + α ≠ 0 := by
    have : b₂ + α = β₂ * (a₂ + c) := by linear_combination e₂ - e₃
    rw [this]
    exact mul_ne_zero hβ₂ (by positivity)
  have hS₂ : Tendsto S₂ atTop (𝓝 a₂) := by
    have h1 := (((hΦ.sub (hS₁.const_mul (b₁ + α))).add
      ((((hN.add_const (a₂ + c)).const_mul m₁).const_add (α + m₀)).mul
        (hN.sub_const (a₂ + c)))).div_const (b₂ + α)).add_const a₂
    simp only [mul_zero, sub_self, add_zero, zero_div, zero_add] at h1
    refine h1.congr fun t => ?_
    have key : (b₂ + α) * (S₂ t - a₂) =
        S₁ t * (b₁ - β₁ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t))) +
          S₂ t * (b₂ - β₂ * I t - (m₀ + m₁ * (S₁ t + S₂ t + I t))) +
          I t * (β₁ * S₁ t + β₂ * S₂ t - α - (m₀ + m₁ * (S₁ t + S₂ t + I t))) -
          (b₁ + α) * S₁ t + (α + m₀ + m₁ * (S₁ t + S₂ t + I t + (a₂ + c))) *
            (S₁ t + S₂ t + I t - (a₂ + c)) := by
      linear_combination (-a₂) * e₂ + (-c) * e₃
    rw [← key]
    field_simp
    ring
  have hI : Tendsto I atTop (𝓝 c) := by
    have h1 := (hN.sub hS₁).sub hS₂
    rw [show a₂ + c - 0 - a₂ = c by ring] at h1
    exact h1.congr fun t => by ring
  exact hS₁.prodMk_nhds (hS₂.prodMk_nhds hI)

end Boundary

-- Lyapunov stability of the equilibrium `(0, a₂, c)` relative to `S₁ ≥ 0`, `S₂, I > 0`.
private theorem boundary_lyapunovStable {a₂ c : ℝ} (hm₁ : 0 < m₁) (ha₂ : 0 < a₂)
    (hc : 0 < c) (e₂ : b₂ - β₂ * c - (m₀ + m₁ * (a₂ + c)) = 0)
    (e₃ : β₂ * a₂ - α - (m₀ + m₁ * (a₂ + c)) = 0)
    (hf : b₁ - β₁ * c - (m₀ + m₁ * (a₂ + c)) < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ S₁ S₂ I : ℝ → ℝ, IsSol b₁ b₂ β₁ β₂ α m₀ m₁ S₁ S₂ I →
      0 ≤ S₁ 0 → 0 < S₂ 0 → 0 < I 0 → dist (S₁ 0, S₂ 0, I 0) (0, a₂, c) < δ →
      ∀ t, 0 ≤ t → dist (S₁ t, S₂ t, I t) (0, a₂, c) < ε := by
  intro ε hε
  have hcont : ∀ {a : ℝ}, 0 < a → ContinuousAt (volterra a) a := fun {a} ha => by
    unfold volterra
    fun_prop (disch := positivity)
  have hMpos : 0 < 2 * (1 + a₂ + c) := by positivity
  obtain ⟨η, hηpos, hη1, hηε, hηM⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε / 2 ∧
      2 * (2 * (1 + a₂ + c)) * η ≤ ε ^ 2 / 2 := by
    refine ⟨min (min 1 (ε / 2)) (ε ^ 2 / (4 * (2 * (1 + a₂ + c)))),
      lt_min (lt_min one_pos (by positivity)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have := mul_le_mul_of_nonneg_left (min_le_right (min 1 (ε / 2))
      (ε ^ 2 / (4 * (2 * (1 + a₂ + c))))) (by positivity : (0 : ℝ) ≤ 2 * (2 * (1 + a₂ + c)))
    have e : 2 * (2 * (1 + a₂ + c)) * (ε ^ 2 / (4 * (2 * (1 + a₂ + c)))) = ε ^ 2 / 2 := by
      field_simp; ring
    linarith
  obtain ⟨δ₂, hδ₂, k₂⟩ := Metric.continuousAt_iff.1 (hcont ha₂) (η / 3)
    (by positivity)
  obtain ⟨δ₃, hδ₃, k₃⟩ := Metric.continuousAt_iff.1 (hcont hc) (η / 3)
    (by positivity)
  refine ⟨min (η / 3) (min δ₂ δ₃), lt_min (by positivity) (lt_min hδ₂ hδ₃),
    fun S₁ S₂ I h hS₁0 hS₂0 hI0 hd t ht => ?_⟩
  simp only [Prod.dist_eq, max_lt_iff] at hd
  obtain ⟨d₁, d₂, d₃⟩ := hd
  have u₁ : S₁ 0 < η / 3 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hS₁0] at d₁
    exact d₁.trans_le (min_le_left _ _)
  have u₂ := k₂ (d₂.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have u₃ := k₃ (d₃.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [(volterra_eq_zero_iff ha₂ ha₂).2 rfl, Real.dist_eq, sub_zero] at u₂
  rw [(volterra_eq_zero_iff hc hc).2 rfl, Real.dist_eq, sub_zero] at u₃
  have hV0 : S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) < η := by
    have := le_abs_self (volterra a₂ (S₂ 0))
    have := le_abs_self (volterra c (I 0))
    linarith
  have hle := lyapB_antitoneOn h hm₁ ha₂ hc e₂ e₃ hf hS₁0 hS₂0 hI0 (mem_Ici.2 le_rfl)
    (mem_Ici.2 ht) ht
  simp only [lyapB] at hle
  have p₁ := h.S₁_nonneg hS₁0 ht
  have p₂ := h.S₂_pos hS₂0 ht
  have p₃ := h.I_pos hI0 ht
  have w₂ := volterra_nonneg ha₂ p₂
  have w₃ := volterra_nonneg hc p₃
  have z₂ : volterra a₂ (S₂ t) ≤ S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) := by linarith
  have z₃ : volterra c (I t) ≤ S₁ 0 + volterra a₂ (S₂ 0) + volterra c (I 0) := by linarith
  have q₂ : S₂ t ≤ 2 * (1 + a₂ + c) := by
    have := le_two_mul_of_volterra_le ha₂ p₂ (C := 1) (by linarith); linarith
  have q₃ : I t ≤ 2 * (1 + a₂ + c) := by
    have := le_two_mul_of_volterra_le hc p₃ (C := 1) (by linarith); linarith
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
  refine ⟨?_, abs_sub_lt_of_volterra ha₂ p₂ (by linarith) q₂ z₂ hV0 hε hηM,
    abs_sub_lt_of_volterra hc p₃ (by linarith) q₃ z₃ hV0 hε hηM⟩
  rw [sub_zero, abs_of_nonneg p₁]
  linarith

end Rates

/-! ### The two-pathogen system with numerical rates -/

section RatesP

variable {b β₁ β₂ α₁ α₂ m₀ m₁ : ℝ}

-- Solutions of the one-host, two-pathogen system with rates `b, β₁, β₂, α₁, α₂` and mortality
-- `m(N) = m₀ + m₁ N`, written with per-capita growth rates.
private structure IsSolP (b β₁ β₂ α₁ α₂ m₀ m₁ : ℝ) (S I₁ I₂ : ℝ → ℝ) : Prop where
  susceptible : ∀ t, 0 ≤ t → HasDerivAt S
    (S t * (b - β₁ * I₁ t - β₂ * I₂ t - (m₀ + m₁ * (S t + I₁ t + I₂ t)))) t
  infected₁ : ∀ t, 0 ≤ t → HasDerivAt I₁
    (I₁ t * (β₁ * S t - α₁ - (m₀ + m₁ * (S t + I₁ t + I₂ t)))) t
  infected₂ : ∀ t, 0 ≤ t → HasDerivAt I₂
    (I₂ t * (β₂ * S t - α₂ - (m₀ + m₁ * (S t + I₁ t + I₂ t)))) t

namespace IsSolP

variable {S I₁ I₂ : ℝ → ℝ}

private theorem cont_S (h : IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂) : ContinuousOn S (Ici 0) :=
  fun t ht => (h.susceptible t ht).continuousAt.continuousWithinAt

private theorem cont_I₁ (h : IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂) : ContinuousOn I₁ (Ici 0) :=
  fun t ht => (h.infected₁ t ht).continuousAt.continuousWithinAt

private theorem cont_I₂ (h : IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂) : ContinuousOn I₂ (Ici 0) :=
  fun t ht => (h.infected₂ t ht).continuousAt.continuousWithinAt

private theorem rate_cont (h : IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂) :
    ContinuousOn (fun t => m₀ + m₁ * (S t + I₁ t + I₂ t)) (Ici 0) :=
  continuousOn_const.add (continuousOn_const.mul ((h.cont_S.add h.cont_I₁).add h.cont_I₂))

private theorem S_pos (h : IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂) (h0 : 0 < S 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < S t :=
  IsSol.pos_of_linear (((continuousOn_const.sub (continuousOn_const.mul h.cont_I₁)).sub
    (continuousOn_const.mul h.cont_I₂)).sub h.rate_cont) h.susceptible h0 ht

private theorem I₁_nonneg (h : IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂) (h0 : 0 ≤ I₁ 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ I₁ t :=
  IsSol.nonneg_of_linear (((continuousOn_const.mul h.cont_S).sub continuousOn_const).sub
    h.rate_cont) h.infected₁ h0 ht

private theorem I₂_pos (h : IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂) (h0 : 0 < I₂ 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < I₂ t :=
  IsSol.pos_of_linear (((continuousOn_const.mul h.cont_S).sub continuousOn_const).sub
    h.rate_cont) h.infected₂ h0 ht

end IsSolP

section BoundaryP

variable {S I₁ I₂ : ℝ → ℝ} {a c : ℝ}

-- The Lyapunov function `V = g(a, S) + I₁ + g(c, I₂)` at the equilibrium `(a, 0, c)`.
private noncomputable def lyapP (a c : ℝ) (S I₁ I₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  volterra a (S t) + I₁ t + volterra c (I₂ t)

private theorem hasDerivAt_lyapP (h : IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂)
    (eS : b - β₂ * c - (m₀ + m₁ * (a + c)) = 0)
    (e₂ : β₂ * a - α₂ - (m₀ + m₁ * (a + c)) = 0)
    (ha : a ≠ 0) (hc : c ≠ 0) {t : ℝ} (ht : 0 ≤ t) (hS : S t ≠ 0) (hI : I₂ t ≠ 0) :
    HasDerivAt (lyapP a c S I₁ I₂)
      ((β₁ * a - α₁ - (m₀ + m₁ * (a + c))) * I₁ t -
        m₁ * (S t + I₁ t + I₂ t - (a + c)) ^ 2) t := by
  have d₁ := (hasDerivAt_volterra ha hS).comp t (h.susceptible t ht)
  have d₃ := (hasDerivAt_volterra hc hI).comp t (h.infected₂ t ht)
  refine ((d₁.add (h.infected₁ t ht)).add d₃).congr_deriv ?_
  have k₁ : (1 - a / S t) *
      (S t * (b - β₁ * I₁ t - β₂ * I₂ t - (m₀ + m₁ * (S t + I₁ t + I₂ t)))) =
      (S t - a) * (b - β₁ * I₁ t - β₂ * I₂ t - (m₀ + m₁ * (S t + I₁ t + I₂ t))) := by
    field_simp
  have k₃ : (1 - c / I₂ t) * (I₂ t * (β₂ * S t - α₂ - (m₀ + m₁ * (S t + I₁ t + I₂ t)))) =
      (I₂ t - c) * (β₂ * S t - α₂ - (m₀ + m₁ * (S t + I₁ t + I₂ t))) := by field_simp
  rw [k₁, k₃]
  linear_combination (S t - a) * eS + (I₂ t - c) * e₂

variable (h : IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂) (hm₁ : 0 < m₁)
  (ha : 0 < a) (hc : 0 < c)
  (eS : b - β₂ * c - (m₀ + m₁ * (a + c)) = 0)
  (e₂ : β₂ * a - α₂ - (m₀ + m₁ * (a + c)) = 0)
  (hf : β₁ * a - α₁ - (m₀ + m₁ * (a + c)) < 0)
  (hS0 : 0 < S 0) (hI₁0 : 0 ≤ I₁ 0) (hI₂0 : 0 < I₂ 0)
include h hm₁ ha hc eS e₂ hf hS0 hI₁0 hI₂0

omit hm₁ hf hI₁0 in
private theorem lyapP_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (lyapP a c S I₁ I₂)
      ((β₁ * a - α₁ - (m₀ + m₁ * (a + c))) * I₁ t -
        m₁ * (S t + I₁ t + I₂ t - (a + c)) ^ 2) t :=
  hasDerivAt_lyapP h eS e₂ ha.ne' hc.ne' ht (h.S_pos hS0 ht).ne' (h.I₂_pos hI₂0 ht).ne'

private theorem lyapP_antitoneOn : AntitoneOn (lyapP a c S I₁ I₂) (Ici 0) := by
  have hd := fun x (hx : 0 ≤ x) => lyapP_hasDerivAt h ha hc eS e₂ hS0 hI₂0 hx
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
  have h1 := h.I₁_nonneg hI₁0 (interior_subset hx)
  have := sq_nonneg (S x + I₁ x + I₂ x - (a + c))
  have : (β₁ * a - α₁ - (m₀ + m₁ * (a + c))) * I₁ x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hf.le h1
  nlinarith

private theorem boundaryP_bounds : ∃ B K : ℝ, 0 ≤ K ∧ ∀ t, 0 ≤ t →
    (0 < S t ∧ S t ≤ B) ∧ (0 ≤ I₁ t ∧ I₁ t ≤ B) ∧ (0 < I₂ t ∧ I₂ t ≤ B) ∧
    |S t * (b - β₁ * I₁ t - β₂ * I₂ t - (m₀ + m₁ * (S t + I₁ t + I₂ t)))| ≤ K ∧
    |I₁ t * (β₁ * S t - α₁ - (m₀ + m₁ * (S t + I₁ t + I₂ t)))| ≤ K ∧
    |I₂ t * (β₂ * S t - α₂ - (m₀ + m₁ * (S t + I₁ t + I₂ t)))| ≤ K := by
  set V0 := volterra a (S 0) + I₁ 0 + volterra c (I₂ 0) with hV0
  set B := V0 + 2 * (V0 + a) + 2 * (V0 + c) with hB
  obtain ⟨C₁, hC₁⟩ := exists_bound_on_box (F := fun x : ℝ × ℝ × ℝ =>
    x.1 * (b - β₁ * x.2.1 - β₂ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) (by fun_prop) B
  obtain ⟨C₂, hC₂⟩ := exists_bound_on_box (F := fun x : ℝ × ℝ × ℝ =>
    x.2.1 * (β₁ * x.1 - α₁ - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) (by fun_prop) B
  obtain ⟨C₃, hC₃⟩ := exists_bound_on_box (F := fun x : ℝ × ℝ × ℝ =>
    x.2.2 * (β₂ * x.1 - α₂ - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2)))) (by fun_prop) B
  refine ⟨B, max (max (max C₁ C₂) C₃) 0, le_max_right _ _, fun t ht => ?_⟩
  have hle := lyapP_antitoneOn h hm₁ ha hc eS e₂ hf hS0 hI₁0 hI₂0 (mem_Ici.2 le_rfl)
    (mem_Ici.2 ht) ht
  have p₁ := h.S_pos hS0 ht
  have p₂ := h.I₁_nonneg hI₁0 ht
  have p₃ := h.I₂_pos hI₂0 ht
  have v₁ := volterra_nonneg ha p₁
  have v₃ := volterra_nonneg hc p₃
  have w₁ := volterra_nonneg ha hS0
  have w₃ := volterra_nonneg hc hI₂0
  simp only [lyapP] at hle
  rw [← hV0] at hle
  have q₁ := le_two_mul_of_volterra_le ha p₁ (C := V0) (by linarith)
  have q₃ := le_two_mul_of_volterra_le hc p₃ (C := V0) (by linarith)
  have hV0nn : 0 ≤ V0 := by rw [hV0]; linarith
  have hSB : S t ≤ B := by rw [hB]; nlinarith
  have hI₁B : I₁ t ≤ B := by rw [hB]; nlinarith
  have hI₂B : I₂ t ≤ B := by rw [hB]; nlinarith
  have hmem : (S t, I₁ t, I₂ t) ∈ Icc 0 B ×ˢ (Icc 0 B ×ˢ Icc 0 B) :=
    ⟨⟨p₁.le, hSB⟩, ⟨p₂, hI₁B⟩, ⟨p₃.le, hI₂B⟩⟩
  refine ⟨⟨p₁, hSB⟩, ⟨p₂, hI₁B⟩, ⟨p₃, hI₂B⟩, ?_, ?_, ?_⟩
  · exact (hC₁ _ hmem).trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  · exact (hC₂ _ hmem).trans (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  · exact (hC₃ _ hmem).trans (le_max_of_le_left (le_max_right _ _))

-- The resident pathogen dies out, `I₁ → 0`, and the total density converges, `N → N*`.
private theorem boundaryP_tendsto_I₁_total :
    Tendsto I₁ atTop (𝓝 0) ∧ Tendsto (fun t => S t + I₁ t + I₂ t) atTop (𝓝 (a + c)) := by
  obtain ⟨B, K, hK, hb⟩ := boundaryP_bounds h hm₁ ha hc eS e₂ hf hS0 hI₁0 hI₂0
  have hWanti := lyapP_antitoneOn h hm₁ ha hc eS e₂ hf hS0 hI₁0 hI₂0
  have hWd := fun t (ht : 0 ≤ t) => lyapP_hasDerivAt h ha hc eS e₂ hS0 hI₂0 ht
  have hW0 : ∀ t, 0 ≤ t → 0 ≤ lyapP a c S I₁ I₂ t := fun t ht =>
    add_nonneg (add_nonneg (volterra_nonneg ha (hb t ht).1.1) (hb t ht).2.1.1)
      (volterra_nonneg hc (hb t ht).2.2.1.1)
  set f := β₁ * a - α₁ - (m₀ + m₁ * (a + c))
  constructor
  · refine MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation
      (W := lyapP a c S I₁ I₂) (t₀ := 0) (M := K) (m := 0) hWanti hW0
      (fun t ht => (hb t ht).2.1.1) ?_ ?_
    · intro s t hs hst
      have h1 := MathlibExt.Analysis.ODE.BarrierDissipation.norm_sub_le_of_deriv (M := K)
        (fun τ hτ => (h.infected₁ τ hτ).hasDerivWithinAt) (fun τ hτ => (hb τ hτ).2.2.2.2.1) hs
        hst
      rw [Real.norm_eq_abs] at h1
      linarith [le_abs_self (I₁ t - I₁ s)]
    · intro ε hε
      refine ⟨-f * ε, by nlinarith, fun s t hs hst hge => ?_⟩
      refine MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le hs hst
        (fun τ hτ => (hWd τ hτ).hasDerivWithinAt) (fun τ hτ => ?_)
      have h1 := hge τ hτ
      have := sq_nonneg (S τ + I₁ τ + I₂ τ - (a + c))
      have : f * I₁ τ ≤ f * ε := mul_le_mul_of_nonpos_left h1 hf.le
      nlinarith
  · have hlim : Tendsto (fun t => |S t + I₁ t + I₂ t - (a + c)|) atTop (𝓝 0) := by
      refine MathlibExt.Analysis.ODE.BarrierDissipation.tendsto_zero_of_dissipation
        (W := lyapP a c S I₁ I₂) (t₀ := 0) (M := K + K + K) (m := 0) hWanti hW0
        (fun t _ => abs_nonneg _) ?_ ?_
      · intro s t hs hst
        have h1 := MathlibExt.Analysis.ODE.BarrierDissipation.norm_sub_le_of_deriv
          (M := K + K + K) (fun τ hτ => (((h.susceptible τ hτ).add (h.infected₁ τ hτ)).add
            (h.infected₂ τ hτ)).hasDerivWithinAt) (fun τ hτ => (abs_add_le _ _).trans
              (add_le_add ((abs_add_le _ _).trans (add_le_add (hb τ hτ).2.2.2.1
                (hb τ hτ).2.2.2.2.1)) (hb τ hτ).2.2.2.2.2)) hs hst
        simp only [Pi.add_apply, Real.norm_eq_abs] at h1
        have h2 := abs_sub_abs_le_abs_sub (S t + I₁ t + I₂ t - (a + c))
          (S s + I₁ s + I₂ s - (a + c))
        have h3 : S t + I₁ t + I₂ t - (a + c) - (S s + I₁ s + I₂ s - (a + c)) =
            S t + I₁ t + I₂ t - (S s + I₁ s + I₂ s) := by ring
        rw [h3] at h2
        linarith
      · intro ε hε
        refine ⟨m₁ * ε ^ 2, by positivity, fun s t hs hst hge => ?_⟩
        refine MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le hs hst
          (fun τ hτ => (hWd τ hτ).hasDerivWithinAt) (fun τ hτ => ?_)
        have h2 : ε ^ 2 ≤ (S τ + I₁ τ + I₂ τ - (a + c)) ^ 2 := by
          rw [← sq_abs (S τ + I₁ τ + I₂ τ - (a + c))]
          exact pow_le_pow_left₀ hε.le (hge τ hτ) 2
        have : f * I₁ τ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hf.le (hb τ (hs.trans hτ.1)).2.1.1
        nlinarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hlim

-- Convergence to `(a, 0, c)`: Barbălat's lemma gives `N' → 0`, and
-- `(b + α₂) (S - a) = N' - (α₂ - α₁) I₁ + (α₂ + m₀ + m₁ (N + N*)) (N - N*)`.
private theorem boundaryP_tendsto (hβ₂ : β₂ ≠ 0) :
    Tendsto (fun t => (S t, I₁ t, I₂ t)) atTop (𝓝 (a, 0, c)) := by
  obtain ⟨B, K, hK, hb⟩ := boundaryP_bounds h hm₁ ha hc eS e₂ hf hS0 hI₁0 hI₂0
  obtain ⟨hI₁, hN⟩ := boundaryP_tendsto_I₁_total h hm₁ ha hc eS e₂ hf hS0 hI₁0 hI₂0
  obtain ⟨K', hlip⟩ := exists_lipschitzOnWith_comp (F := fun x : ℝ × ℝ × ℝ =>
    x.1 * (b - β₁ * x.2.1 - β₂ * x.2.2 - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))) +
      x.2.1 * (β₁ * x.1 - α₁ - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))) +
      x.2.2 * (β₂ * x.1 - α₂ - (m₀ + m₁ * (x.1 + x.2.1 + x.2.2))))
    (B := B) (by fun_prop) hK h.susceptible h.infected₁ h.infected₂
    (fun t ht => ⟨(hb t ht).2.2.2.1, (hb t ht).2.2.2.2.1, (hb t ht).2.2.2.2.2⟩)
    (fun t ht => ⟨⟨(hb t ht).1.1.le, (hb t ht).1.2⟩, ⟨(hb t ht).2.1.1, (hb t ht).2.1.2⟩,
      ⟨(hb t ht).2.2.1.1.le, (hb t ht).2.2.1.2⟩⟩)
  have hΦ := MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith hN
    (fun t ht => ((h.susceptible t ht).add (h.infected₁ t ht)).add (h.infected₂ t ht)) hlip
  have hbα : b + α₂ ≠ 0 := by
    have : b + α₂ = β₂ * (a + c) := by linear_combination eS - e₂
    rw [this]
    exact mul_ne_zero hβ₂ (by positivity)
  have hS : Tendsto S atTop (𝓝 a) := by
    have h1 := (((hΦ.sub (hI₁.const_mul (α₂ - α₁))).add
      ((((hN.add_const (a + c)).const_mul m₁).const_add (α₂ + m₀)).mul
        (hN.sub_const (a + c)))).div_const (b + α₂)).add_const a
    simp only [mul_zero, sub_self, add_zero, zero_div, zero_add] at h1
    refine h1.congr fun t => ?_
    have key : (b + α₂) * (S t - a) =
        S t * (b - β₁ * I₁ t - β₂ * I₂ t - (m₀ + m₁ * (S t + I₁ t + I₂ t))) +
          I₁ t * (β₁ * S t - α₁ - (m₀ + m₁ * (S t + I₁ t + I₂ t))) +
          I₂ t * (β₂ * S t - α₂ - (m₀ + m₁ * (S t + I₁ t + I₂ t))) -
          (α₂ - α₁) * I₁ t + (α₂ + m₀ + m₁ * (S t + I₁ t + I₂ t + (a + c))) *
            (S t + I₁ t + I₂ t - (a + c)) := by
      linear_combination (-a) * eS + (-c) * e₂
    rw [← key]
    field_simp
    ring
  have hI₂ : Tendsto I₂ atTop (𝓝 c) := by
    have h1 := (hN.sub hS).sub hI₁
    rw [show a + c - a - 0 = c by ring] at h1
    exact h1.congr fun t => by ring
  exact hS.prodMk_nhds (hI₁.prodMk_nhds hI₂)

end BoundaryP

-- Lyapunov stability of the equilibrium `(a, 0, c)` relative to `S > 0`, `I₁ ≥ 0`, `I₂ > 0`.
private theorem boundaryP_lyapunovStable {a c : ℝ} (hm₁ : 0 < m₁) (ha : 0 < a)
    (hc : 0 < c) (eS : b - β₂ * c - (m₀ + m₁ * (a + c)) = 0)
    (e₂ : β₂ * a - α₂ - (m₀ + m₁ * (a + c)) = 0)
    (hf : β₁ * a - α₁ - (m₀ + m₁ * (a + c)) < 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ S I₁ I₂ : ℝ → ℝ, IsSolP b β₁ β₂ α₁ α₂ m₀ m₁ S I₁ I₂ →
      0 < S 0 → 0 ≤ I₁ 0 → 0 < I₂ 0 → dist (S 0, I₁ 0, I₂ 0) (a, 0, c) < δ →
      ∀ t, 0 ≤ t → dist (S t, I₁ t, I₂ t) (a, 0, c) < ε := by
  intro ε hε
  have hcont : ∀ {a : ℝ}, 0 < a → ContinuousAt (volterra a) a := fun {a} ha => by
    unfold volterra
    fun_prop (disch := positivity)
  have hMpos : 0 < 2 * (1 + a + c) := by positivity
  obtain ⟨η, hηpos, hη1, hηε, hηM⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε / 2 ∧
      2 * (2 * (1 + a + c)) * η ≤ ε ^ 2 / 2 := by
    refine ⟨min (min 1 (ε / 2)) (ε ^ 2 / (4 * (2 * (1 + a + c)))),
      lt_min (lt_min one_pos (by positivity)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have := mul_le_mul_of_nonneg_left (min_le_right (min 1 (ε / 2))
      (ε ^ 2 / (4 * (2 * (1 + a + c))))) (by positivity : (0 : ℝ) ≤ 2 * (2 * (1 + a + c)))
    have e : 2 * (2 * (1 + a + c)) * (ε ^ 2 / (4 * (2 * (1 + a + c)))) = ε ^ 2 / 2 := by
      field_simp; ring
    linarith
  obtain ⟨δ₁, hδ₁, k₁⟩ := Metric.continuousAt_iff.1 (hcont ha) (η / 3)
    (by positivity)
  obtain ⟨δ₃, hδ₃, k₃⟩ := Metric.continuousAt_iff.1 (hcont hc) (η / 3)
    (by positivity)
  refine ⟨min (η / 3) (min δ₁ δ₃), lt_min (by positivity) (lt_min hδ₁ hδ₃),
    fun S I₁ I₂ h hS0 hI₁0 hI₂0 hd t ht => ?_⟩
  simp only [Prod.dist_eq, max_lt_iff] at hd
  obtain ⟨d₁, d₂, d₃⟩ := hd
  have u₂ : I₁ 0 < η / 3 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hI₁0] at d₂
    exact d₂.trans_le (min_le_left _ _)
  have u₁ := k₁ (d₁.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have u₃ := k₃ (d₃.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [(volterra_eq_zero_iff ha ha).2 rfl, Real.dist_eq, sub_zero] at u₁
  rw [(volterra_eq_zero_iff hc hc).2 rfl, Real.dist_eq, sub_zero] at u₃
  have hV0 : volterra a (S 0) + I₁ 0 + volterra c (I₂ 0) < η := by
    have := le_abs_self (volterra a (S 0))
    have := le_abs_self (volterra c (I₂ 0))
    linarith
  have hle := lyapP_antitoneOn h hm₁ ha hc eS e₂ hf hS0 hI₁0 hI₂0 (mem_Ici.2 le_rfl)
    (mem_Ici.2 ht) ht
  simp only [lyapP] at hle
  have p₁ := h.S_pos hS0 ht
  have p₂ := h.I₁_nonneg hI₁0 ht
  have p₃ := h.I₂_pos hI₂0 ht
  have w₁ := volterra_nonneg ha p₁
  have w₃ := volterra_nonneg hc p₃
  have z₁ : volterra a (S t) ≤ volterra a (S 0) + I₁ 0 + volterra c (I₂ 0) := by linarith
  have z₃ : volterra c (I₂ t) ≤ volterra a (S 0) + I₁ 0 + volterra c (I₂ 0) := by linarith
  have q₁ : S t ≤ 2 * (1 + a + c) := by
    have := le_two_mul_of_volterra_le ha p₁ (C := 1) (by linarith); linarith
  have q₃ : I₂ t ≤ 2 * (1 + a + c) := by
    have := le_two_mul_of_volterra_le hc p₃ (C := 1) (by linarith); linarith
  simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
  refine ⟨abs_sub_lt_of_volterra ha p₁ (by linarith) q₁ z₁ hV0 hε hηM, ?_,
    abs_sub_lt_of_volterra hc p₃ (by linarith) q₃ z₃ hV0 hε hηM⟩
  rw [sub_zero, abs_of_nonneg p₂]
  linarith

end RatesP

end Domains.Biology.Ecology.HostPathogenCoevolution

@[expose] public section

open Filter Set Real
open scoped Topology

namespace Domains.Biology.Ecology.HostPathogenCoevolution

open Domains.Biology.Ecology.SingularStrategyClassification (mul_neg_of_fitnessGradient_ne_zero)

namespace Params

variable (P : Params)

/-- **Solutions of the two-host model.** Host strains with resistances `x₁₁` and `x₁₂` and
susceptible densities `S₁`, `S₂`, and one pathogen with virulence `x₂` and infected density `I`,
with `N = S₁ + S₂ + I` and `m(N) = m₀ + m₁ N`, satisfy
`S₁' = b(x₁₁) S₁ - β(x₁₁ - x₂) S₁ I - m(N) S₁`, `S₂' = b(x₁₂) S₂ - β(x₁₂ - x₂) S₂ I - m(N) S₂` and
`I' = β(x₁₁ - x₂) S₁ I + β(x₁₂ - x₂) S₂ I - α(x₂) I - m(N) I` at every `t ≥ 0`; the derivative at
`t = 0` is two-sided.

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): models (19) and (35). -/
structure IsSolutionTwoHosts (x₁₁ x₁₂ x₂ : ℝ) (S₁ S₂ I : ℝ → ℝ) : Prop where
  /-- The equation of the first host strain. -/
  host₁ : ∀ t, 0 ≤ t → HasDerivAt S₁ (P.b x₁₁ * S₁ t - P.β (x₁₁ - x₂) * S₁ t * I t -
    P.mortality (S₁ t + S₂ t + I t) * S₁ t) t
  /-- The equation of the second host strain. -/
  host₂ : ∀ t, 0 ≤ t → HasDerivAt S₂ (P.b x₁₂ * S₂ t - P.β (x₁₂ - x₂) * S₂ t * I t -
    P.mortality (S₁ t + S₂ t + I t) * S₂ t) t
  /-- The infected equation. -/
  infected : ∀ t, 0 ≤ t → HasDerivAt I (P.β (x₁₁ - x₂) * S₁ t * I t +
    P.β (x₁₂ - x₂) * S₂ t * I t - P.α x₂ * I t - P.mortality (S₁ t + S₂ t + I t) * I t) t

variable {P}

private theorem IsSolutionTwoHosts.isSol {x₁₁ x₁₂ x₂ : ℝ} {S₁ S₂ I : ℝ → ℝ}
    (h : P.IsSolutionTwoHosts x₁₁ x₁₂ x₂ S₁ S₂ I) :
    IsSol (P.b x₁₁) (P.b x₁₂) (P.β (x₁₁ - x₂)) (P.β (x₁₂ - x₂)) (P.α x₂) P.m₀ P.m₁ S₁ S₂ I where
  host₁ t ht := (h.host₁ t ht).congr_deriv (by simp only [mortality]; ring)
  host₂ t ht := (h.host₂ t ht).congr_deriv (by simp only [mortality]; ring)
  infected t ht := (h.infected t ht).congr_deriv (by simp only [mortality]; ring)

/-- **Global stability of the two-host endemic equilibrium.** Let `m₀, m₁ > 0`, and at host
resistances `x₁₁, x₁₂` and pathogen virulence `x₂` let `β(x₁₁ - x₂), β(x₁₂ - x₂) > 0` with
`β(x₁₁ - x₂) ≠ β(x₁₂ - x₂)`. If `(S₁*, S₂*, I*)` is an equilibrium of the two-host model with
`S₁*, S₂*, I* > 0`, then it is Lyapunov stable relative to the open positive orthant (for every
`ε > 0` there is `δ > 0` such that every solution with `S₁(0), S₂(0), I(0) > 0` within distance `δ`
of it stays within distance `ε` of it for all `t ≥ 0`, in the maximum norm), and every solution with
`S₁(0), S₂(0), I(0) > 0` converges to it.

Yang, Ma and Zu's version (Proposition 3): under condition (20), which makes the equilibrium
(21) positive, it is globally asymptotically stable in `{S₁ ≥ 0, S₂ > 0, I > 0}`, for positive
rates. That region is too large: `S₁ = 0` is invariant, so solutions starting there do not
converge to an equilibrium with `S₁* > 0`; the open orthant here is the correction.

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): Proposition 3. -/
theorem twoHost_globallyAsymptoticallyStable {x₁₁ x₁₂ x₂ a₁ a₂ c : ℝ}
    (hβ₁ : 0 < P.β (x₁₁ - x₂)) (hβ₂ : 0 < P.β (x₁₂ - x₂))
    (hβ : P.β (x₁₁ - x₂) ≠ P.β (x₁₂ - x₂)) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    (e₁ : P.b x₁₁ * a₁ - P.β (x₁₁ - x₂) * a₁ * c - P.mortality (a₁ + a₂ + c) * a₁ = 0)
    (e₂ : P.b x₁₂ * a₂ - P.β (x₁₂ - x₂) * a₂ * c - P.mortality (a₁ + a₂ + c) * a₂ = 0)
    (e₃ : P.β (x₁₁ - x₂) * a₁ * c + P.β (x₁₂ - x₂) * a₂ * c - P.α x₂ * c -
      P.mortality (a₁ + a₂ + c) * c = 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁₁ x₁₂ x₂ S₁ S₂ I →
      0 < S₁ 0 → 0 < S₂ 0 → 0 < I 0 → dist (S₁ 0, S₂ 0, I 0) (a₁, a₂, c) < δ →
      ∀ t, 0 ≤ t → dist (S₁ t, S₂ t, I t) (a₁, a₂, c) < ε) ∧
    ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁₁ x₁₂ x₂ S₁ S₂ I →
      0 < S₁ 0 → 0 < S₂ 0 → 0 < I 0 →
      Tendsto (fun t => (S₁ t, S₂ t, I t)) atTop (𝓝 (a₁, a₂, c)) := by
  have hm₁ := P.m₁_pos
  have f₁ : P.b x₁₁ - P.β (x₁₁ - x₂) * c - (P.m₀ + P.m₁ * (a₁ + a₂ + c)) = 0 := by
    have : (P.b x₁₁ - P.β (x₁₁ - x₂) * c - (P.m₀ + P.m₁ * (a₁ + a₂ + c))) * a₁ = 0 := by
      simp only [mortality] at e₁; linear_combination e₁
    exact (mul_eq_zero.1 this).resolve_right ha₁.ne'
  have f₂ : P.b x₁₂ - P.β (x₁₂ - x₂) * c - (P.m₀ + P.m₁ * (a₁ + a₂ + c)) = 0 := by
    have : (P.b x₁₂ - P.β (x₁₂ - x₂) * c - (P.m₀ + P.m₁ * (a₁ + a₂ + c))) * a₂ = 0 := by
      simp only [mortality] at e₂; linear_combination e₂
    exact (mul_eq_zero.1 this).resolve_right ha₂.ne'
  have f₃ : P.β (x₁₁ - x₂) * a₁ + P.β (x₁₂ - x₂) * a₂ - P.α x₂ -
      (P.m₀ + P.m₁ * (a₁ + a₂ + c)) = 0 := by
    have : (P.β (x₁₁ - x₂) * a₁ + P.β (x₁₂ - x₂) * a₂ - P.α x₂ -
        (P.m₀ + P.m₁ * (a₁ + a₂ + c))) * c = 0 := by
      simp only [mortality] at e₃; linear_combination e₃
    exact (mul_eq_zero.1 this).resolve_right hc.ne'
  have hP : P.β (x₁₁ - x₂) * a₁ + P.β (x₁₂ - x₂) * a₂ ≠ 0 := by positivity
  exact ⟨fun ε hε => by
      obtain ⟨δ, hδ, hδ'⟩ := interior_lyapunovStable hm₁ ha₁ ha₂ hc f₁ f₂ f₃ ε hε
      exact ⟨δ, hδ, fun S₁ S₂ I h => hδ' S₁ S₂ I h.isSol⟩,
    fun S₁ S₂ I h hS₁0 hS₂0 hI0 =>
      interior_tendsto h.isSol hm₁ ha₁ ha₂ hc f₁ f₂ f₃ hS₁0 hS₂0 hI0 hP hβ⟩

-- Global stability of the mutant-only equilibrium. Let `m₀, m₁ > 0`, and let a mutant host
-- with resistance `y₁` and the pathogen with virulence `x₂` have `b(y₁), α(x₂), β(y₁ - x₂) > 0`
-- and `R₀(y₁, x₂) > 1`, so that the mutant-only community has the endemic equilibrium
-- `(S*(y₁, x₂), I*(y₁, x₂))`. If a resident host with resistance `x₁` cannot invade it,
-- `f₁(x₁; y₁, x₂) < 0`, then in the two-host model with strains `x₁` (density `S₁`) and `y₁`
-- (density `S₂`) the equilibrium `(0, S*(y₁, x₂), I*(y₁, x₂))` is Lyapunov stable relative to
-- `{S₁ ≥ 0, S₂ > 0, I > 0}`, and every solution with `S₁(0) ≥ 0`, `S₂(0) > 0` and `I(0) > 0`
-- converges to it.
--
-- Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
-- (PMC9309463): Proposition 2.
theorem mutantHost_globallyAsymptoticallyStable {x₁ y₁ x₂ : ℝ} (hb : 0 < P.b y₁)
    (hα : 0 < P.α x₂) (hβ : 0 < P.β (y₁ - x₂)) (hR : 1 < P.R0 y₁ x₂)
    (hf : P.hostFitness x₁ y₁ x₂ < 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁ y₁ x₂ S₁ S₂ I →
      0 ≤ S₁ 0 → 0 < S₂ 0 → 0 < I 0 →
      dist (S₁ 0, S₂ 0, I 0) (0, P.endemicS y₁ x₂, P.endemicI y₁ x₂) < δ →
      ∀ t, 0 ≤ t → dist (S₁ t, S₂ t, I t) (0, P.endemicS y₁ x₂, P.endemicI y₁ x₂) < ε) ∧
    ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁ y₁ x₂ S₁ S₂ I →
      0 ≤ S₁ 0 → 0 < S₂ 0 → 0 < I 0 →
      Tendsto (fun t => (S₁ t, S₂ t, I t)) atTop
        (𝓝 (0, P.endemicS y₁ x₂, P.endemicI y₁ x₂)) := by
  have hm₁ := P.m₁_pos
  have ha := endemicS_pos hb hα hβ
  have hc := (endemicI_pos_iff hb hα hβ).2 hR
  have e₂ := endemic_eq_susceptible (P := P) hβ.ne'
  have e₃ := endemic_eq_infected (P := P) hβ.ne'
  simp only [mortality] at e₂ e₃
  have hf' : P.b x₁ - P.β (x₁ - x₂) * P.endemicI y₁ x₂ -
      (P.m₀ + P.m₁ * (P.endemicS y₁ x₂ + P.endemicI y₁ x₂)) < 0 := hf
  exact ⟨fun ε hε => by
      obtain ⟨δ, hδ, hδ'⟩ := boundary_lyapunovStable hm₁ ha hc e₂ e₃ hf' ε hε
      exact ⟨δ, hδ, fun S₁ S₂ I h => hδ' S₁ S₂ I h.isSol⟩,
    fun S₁ S₂ I h hS₁0 hS₂0 hI0 =>
      boundary_tendsto h.isSol hm₁ ha hc e₂ e₃ hf' hS₁0 hS₂0 hI0 hβ.ne'⟩

/-- **Host–pathogen model: invasion implies substitution of a non-singular resident host.** Let
`m₀, m₁ > 0`, let `b` and `β` be continuously differentiable near `x₁` and `x₁ - x₂`, with
`b(x₁), α(x₂), β(x₁ - x₂) > 0` and `R₀(x₁, x₂) > 1`, and let the resident host resistance `x₁` not
be singular, `g₁(x₁, x₂) ≠ 0`. Then there is `δ > 0` such that every mutant host with
`0 < |y₁ - x₁| < δ` that can invade, `f₁(y₁; x₁, x₂) > 0`, replaces the resident: `R₀(y₁, x₂) > 1`,
the resident cannot invade the mutant's community, `f₁(x₁; y₁, x₂) < 0`, and in the two-host model
with strains `x₁` and `y₁` the mutant-only equilibrium `(0, S*(y₁, x₂), I*(y₁, x₂))` is Lyapunov
stable relative to `{S₁ ≥ 0, S₂ > 0, I > 0}` and attracts every solution with `S₁(0) ≥ 0`,
`S₂(0) > 0` and `I(0) > 0`.

Yang, Ma and Zu's version (Proposition 2): if the mutation is small, the mutant is rare and the
resident trait is far from a singular strategy, a successful invasion of a mutant host causes a
trait substitution.

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): Proposition 2. -/
theorem hostInvasion_substitution {x₁ x₂ : ℝ} (hb : ContDiffAt ℝ 1 P.b x₁)
    (hβ : ContDiffAt ℝ 1 P.β (x₁ - x₂)) (hb0 : 0 < P.b x₁)
    (hα0 : 0 < P.α x₂) (hβ0 : 0 < P.β (x₁ - x₂)) (hR : 1 < P.R0 x₁ x₂)
    (hg : P.hostGradient x₁ x₂ ≠ 0) :
    ∃ δ > 0, ∀ y₁, 0 < |y₁ - x₁| → |y₁ - x₁| < δ → 0 < P.hostFitness y₁ x₁ x₂ →
      1 < P.R0 y₁ x₂ ∧ P.hostFitness x₁ y₁ x₂ < 0 ∧
      (∀ ε > 0, ∃ δ' > 0, ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁ y₁ x₂ S₁ S₂ I →
        0 ≤ S₁ 0 → 0 < S₂ 0 → 0 < I 0 →
        dist (S₁ 0, S₂ 0, I 0) (0, P.endemicS y₁ x₂, P.endemicI y₁ x₂) < δ' →
        ∀ t, 0 ≤ t → dist (S₁ t, S₂ t, I t) (0, P.endemicS y₁ x₂, P.endemicI y₁ x₂) < ε) ∧
      ∀ S₁ S₂ I : ℝ → ℝ, P.IsSolutionTwoHosts x₁ y₁ x₂ S₁ S₂ I →
        0 ≤ S₁ 0 → 0 < S₂ 0 → 0 < I 0 →
        Tendsto (fun t => (S₁ t, S₂ t, I t)) atTop
          (𝓝 (0, P.endemicS y₁ x₂, P.endemicI y₁ x₂)) := by
  have hm₁ := P.m₁_pos
  -- nearby mutants keep positive rates and `R₀ > 1`
  have hbc : ContinuousAt P.b x₁ := hb.continuousAt
  have hβc : ContinuousAt (fun y => P.β (y - x₂)) x₁ :=
    ContinuousAt.comp (g := P.β) (f := fun y => y - x₂) hβ.continuousAt
      (continuous_sub_right x₂).continuousAt
  have hRc : ContinuousAt (fun y => P.R0 y x₂) x₁ := by
    simp only [R0]
    exact (hβc.mul (hbc.sub continuousAt_const)).div ((hbc.add continuousAt_const).mul
      continuousAt_const) (by positivity)
  have hev : ∀ᶠ y in 𝓝 x₁, 0 < P.b y ∧ 0 < P.β (y - x₂) ∧ 1 < P.R0 y x₂ :=
    (hbc.eventually (lt_mem_nhds hb0)).and ((hβc.eventually (lt_mem_nhds hβ0)).and
      (hRc.eventually (lt_mem_nhds hR)))
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 hev
  -- the sign flip
  have hdiag : ∀ᶠ t in 𝓝 x₁, P.hostFitness t t x₂ = 0 := by
    filter_upwards [(hβc.eventually (lt_mem_nhds hβ0))] with t ht
    exact hostFitness_self ht.ne'
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := mul_neg_of_fitnessGradient_ne_zero
    (s := fun x y => P.hostFitness y x x₂)
    ((contDiffAt_hostFitness hb hβ hβ0.ne').differentiableAt one_ne_zero) hdiag hg
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y₁ hy0 hyδ hinv => ?_⟩
  obtain ⟨hby, hβy, hRy⟩ := hδ₁' (by rw [Real.dist_eq]; exact hyδ.trans_le (min_le_left _ _))
  have hprod := hδ₂' y₁ hy0 (hyδ.trans_le (min_le_right _ _))
  have hf : P.hostFitness x₁ y₁ x₂ < 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 ≤ P.hostFitness y₁ x₁ x₂ * P.hostFitness x₁ y₁ x₂ :=
      mul_nonneg hinv.le hcon
    exact absurd hprod (not_lt.2 this)
  exact ⟨hRy, hf, mutantHost_globallyAsymptoticallyStable hby hα0 hβy hRy hf⟩

/-- **Solutions of the two-pathogen model.** One host with resistance `x₁` and susceptible density
`S`, and pathogen strains with virulences `x₂₁` and `x₂₂` and infected densities `I₁`, `I₂`, with
`N = S + I₁ + I₂` and `m(N) = m₀ + m₁ N`, satisfy
`S' = b(x₁) S - β(x₁ - x₂₁) S I₁ - β(x₁ - x₂₂) S I₂ - m(N) S`,
`I₁' = β(x₁ - x₂₁) S I₁ - α(x₂₁) I₁ - m(N) I₁` and `I₂' = β(x₁ - x₂₂) S I₂ - α(x₂₂) I₂ - m(N) I₂` at
every `t ≥ 0`; the derivative at `t = 0` is two-sided.

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): models (27) and (37). -/
structure IsSolutionTwoPathogens (x₁ x₂₁ x₂₂ : ℝ) (S I₁ I₂ : ℝ → ℝ) : Prop where
  /-- The susceptible equation. -/
  susceptible : ∀ t, 0 ≤ t → HasDerivAt S (P.b x₁ * S t - P.β (x₁ - x₂₁) * S t * I₁ t -
    P.β (x₁ - x₂₂) * S t * I₂ t - P.mortality (S t + I₁ t + I₂ t) * S t) t
  /-- The equation of hosts infected by the first pathogen strain. -/
  infected₁ : ∀ t, 0 ≤ t → HasDerivAt I₁ (P.β (x₁ - x₂₁) * S t * I₁ t - P.α x₂₁ * I₁ t -
    P.mortality (S t + I₁ t + I₂ t) * I₁ t) t
  /-- The equation of hosts infected by the second pathogen strain. -/
  infected₂ : ∀ t, 0 ≤ t → HasDerivAt I₂ (P.β (x₁ - x₂₂) * S t * I₂ t - P.α x₂₂ * I₂ t -
    P.mortality (S t + I₁ t + I₂ t) * I₂ t) t

private theorem IsSolutionTwoPathogens.isSolP {x₁ x₂₁ x₂₂ : ℝ} {S I₁ I₂ : ℝ → ℝ}
    (h : P.IsSolutionTwoPathogens x₁ x₂₁ x₂₂ S I₁ I₂) :
    IsSolP (P.b x₁) (P.β (x₁ - x₂₁)) (P.β (x₁ - x₂₂)) (P.α x₂₁) (P.α x₂₂) P.m₀ P.m₁ S I₁ I₂ where
  susceptible t ht := (h.susceptible t ht).congr_deriv (by simp only [mortality]; ring)
  infected₁ t ht := (h.infected₁ t ht).congr_deriv (by simp only [mortality]; ring)
  infected₂ t ht := (h.infected₂ t ht).congr_deriv (by simp only [mortality]; ring)

-- Global stability of the mutant-pathogen-only equilibrium. Let `m₀, m₁ > 0`, and let the
-- host with resistance `x₁` and a mutant pathogen with virulence `y₂` have
-- `b(x₁), α(y₂), β(x₁ - y₂) > 0` and `R₀(x₁, y₂) > 1`, so that the mutant-only community has the
-- endemic equilibrium `(S*(x₁, y₂), I*(x₁, y₂))`. If a resident pathogen with virulence `x₂`
-- cannot invade it, `f₂(x₂; x₁, y₂) < 0`, then in the two-pathogen model with strains `x₂`
-- (density `I₁`) and `y₂` (density `I₂`) the equilibrium `(S*(x₁, y₂), 0, I*(x₁, y₂))` is Lyapunov
-- stable relative to `{S > 0, I₁ ≥ 0, I₂ > 0}`, and every solution with `S(0) > 0`, `I₁(0) ≥ 0`
-- and `I₂(0) > 0` converges to it.
--
-- Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
-- (PMC9309463): Proposition 2 and the remark after it.
theorem mutantPathogen_globallyAsymptoticallyStable {x₁ x₂ y₂ : ℝ} (hb : 0 < P.b x₁)
    (hα : 0 < P.α y₂) (hβ : 0 < P.β (x₁ - y₂)) (hR : 1 < P.R0 x₁ y₂)
    (hf : P.pathogenFitness x₂ x₁ y₂ < 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ S I₁ I₂ : ℝ → ℝ, P.IsSolutionTwoPathogens x₁ x₂ y₂ S I₁ I₂ →
      0 < S 0 → 0 ≤ I₁ 0 → 0 < I₂ 0 →
      dist (S 0, I₁ 0, I₂ 0) (P.endemicS x₁ y₂, 0, P.endemicI x₁ y₂) < δ →
      ∀ t, 0 ≤ t → dist (S t, I₁ t, I₂ t) (P.endemicS x₁ y₂, 0, P.endemicI x₁ y₂) < ε) ∧
    ∀ S I₁ I₂ : ℝ → ℝ, P.IsSolutionTwoPathogens x₁ x₂ y₂ S I₁ I₂ →
      0 < S 0 → 0 ≤ I₁ 0 → 0 < I₂ 0 →
      Tendsto (fun t => (S t, I₁ t, I₂ t)) atTop
        (𝓝 (P.endemicS x₁ y₂, 0, P.endemicI x₁ y₂)) := by
  have hm₁ := P.m₁_pos
  have ha := endemicS_pos hb hα hβ
  have hc := (endemicI_pos_iff hb hα hβ).2 hR
  have eS := endemic_eq_susceptible (P := P) hβ.ne'
  have e₂ := endemic_eq_infected (P := P) hβ.ne'
  simp only [mortality] at eS e₂
  have hf' : P.β (x₁ - x₂) * P.endemicS x₁ y₂ - P.α x₂ -
      (P.m₀ + P.m₁ * (P.endemicS x₁ y₂ + P.endemicI x₁ y₂)) < 0 := hf
  exact ⟨fun ε hε => by
      obtain ⟨δ, hδ, hδ'⟩ := boundaryP_lyapunovStable hm₁ ha hc eS e₂ hf' ε hε
      exact ⟨δ, hδ, fun S I₁ I₂ h => hδ' S I₁ I₂ h.isSolP⟩,
    fun S I₁ I₂ h hS0 hI₁0 hI₂0 =>
      boundaryP_tendsto h.isSolP hm₁ ha hc eS e₂ hf' hS0 hI₁0 hI₂0 hβ.ne'⟩

/-- **Host–pathogen model: invasion implies substitution of a non-singular resident pathogen.** Let
`m₀, m₁ > 0`, let `α` and `β` be continuously differentiable near `x₂` and `x₁ - x₂`, with
`b(x₁), α(x₂), β(x₁ - x₂) > 0` and `R₀(x₁, x₂) > 1`, and let the resident pathogen virulence
`x₂` not be singular, `g₂(x₁, x₂) ≠ 0`. Then there is `δ > 0` such that every mutant pathogen with
`0 < |y₂ - x₂| < δ` that can invade, `f₂(y₂; x₁, x₂) > 0`, replaces the resident: `R₀(x₁, y₂) > 1`,
the resident cannot invade the mutant's community, `f₂(x₂; x₁, y₂) < 0`, and in the two-pathogen
model with strains `x₂` and `y₂` the mutant-only equilibrium `(S*(x₁, y₂), 0, I*(x₁, y₂))` is
Lyapunov stable relative to `{S > 0, I₁ ≥ 0, I₂ > 0}` and attracts every solution with `S(0) > 0`,
`I₁(0) ≥ 0` and `I₂(0) > 0`.

Yang, Ma and Zu's version (the remark after Proposition 2): the successful invasion of a mutant
pathogen results in a trait substitution, as for host mutants.

Source: Yang, Ma and Zu, J. Math. Biol. 85 (2022) 15, as read in the open-access version
(PMC9309463): Proposition 2 and the remark after it. -/
theorem pathogenInvasion_substitution {x₁ x₂ : ℝ} (hα : ContDiffAt ℝ 1 P.α x₂)
    (hβ : ContDiffAt ℝ 1 P.β (x₁ - x₂)) (hb0 : 0 < P.b x₁)
    (hα0 : 0 < P.α x₂) (hβ0 : 0 < P.β (x₁ - x₂)) (hR : 1 < P.R0 x₁ x₂)
    (hg : P.pathogenGradient x₁ x₂ ≠ 0) :
    ∃ δ > 0, ∀ y₂, 0 < |y₂ - x₂| → |y₂ - x₂| < δ → 0 < P.pathogenFitness y₂ x₁ x₂ →
      1 < P.R0 x₁ y₂ ∧ P.pathogenFitness x₂ x₁ y₂ < 0 ∧
      (∀ ε > 0, ∃ δ' > 0, ∀ S I₁ I₂ : ℝ → ℝ, P.IsSolutionTwoPathogens x₁ x₂ y₂ S I₁ I₂ →
        0 < S 0 → 0 ≤ I₁ 0 → 0 < I₂ 0 →
        dist (S 0, I₁ 0, I₂ 0) (P.endemicS x₁ y₂, 0, P.endemicI x₁ y₂) < δ' →
        ∀ t, 0 ≤ t → dist (S t, I₁ t, I₂ t) (P.endemicS x₁ y₂, 0, P.endemicI x₁ y₂) < ε) ∧
      ∀ S I₁ I₂ : ℝ → ℝ, P.IsSolutionTwoPathogens x₁ x₂ y₂ S I₁ I₂ →
        0 < S 0 → 0 ≤ I₁ 0 → 0 < I₂ 0 →
        Tendsto (fun t => (S t, I₁ t, I₂ t)) atTop
          (𝓝 (P.endemicS x₁ y₂, 0, P.endemicI x₁ y₂)) := by
  have hm₁ := P.m₁_pos
  have hαc : ContinuousAt P.α x₂ := hα.continuousAt
  have hβc : ContinuousAt (fun y => P.β (x₁ - y)) x₂ :=
    ContinuousAt.comp (g := P.β) (f := fun y => x₁ - y) hβ.continuousAt
      (continuous_sub_left x₁).continuousAt
  have hRc : ContinuousAt (fun y => P.R0 x₁ y) x₂ := by
    simp only [R0]
    exact (hβc.mul continuousAt_const).div (((continuousAt_const).add hαc).mul
      continuousAt_const) (by positivity)
  have hev : ∀ᶠ y in 𝓝 x₂, 0 < P.α y ∧ 0 < P.β (x₁ - y) ∧ 1 < P.R0 x₁ y :=
    (hαc.eventually (lt_mem_nhds hα0)).and ((hβc.eventually (lt_mem_nhds hβ0)).and
      (hRc.eventually (lt_mem_nhds hR)))
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.1 hev
  have hdiag : ∀ᶠ t in 𝓝 x₂, P.pathogenFitness t x₁ t = 0 := by
    filter_upwards [(hβc.eventually (lt_mem_nhds hβ0))] with t ht
    exact pathogenFitness_self ht.ne'
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := mul_neg_of_fitnessGradient_ne_zero
    (s := fun x y => P.pathogenFitness y x₁ x)
    ((contDiffAt_pathogenFitness hα hβ hβ0.ne').differentiableAt one_ne_zero) hdiag hg
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y₂ hy0 hyδ hinv => ?_⟩
  obtain ⟨hαy, hβy, hRy⟩ := hδ₁' (by rw [Real.dist_eq]; exact hyδ.trans_le (min_le_left _ _))
  have hprod := hδ₂' y₂ hy0 (hyδ.trans_le (min_le_right _ _))
  have hf : P.pathogenFitness x₂ x₁ y₂ < 0 := by
    by_contra hcon
    push Not at hcon
    exact absurd hprod (not_lt.2 (mul_nonneg hinv.le hcon))
  exact ⟨hRy, hf, mutantPathogen_globallyAsymptoticallyStable hb0 hαy hβy hRy hf⟩

end Params

end Domains.Biology.Ecology.HostPathogenCoevolution
