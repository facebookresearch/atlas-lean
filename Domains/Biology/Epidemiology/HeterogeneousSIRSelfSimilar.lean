/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Domains.Biology.Epidemiology.SIRExistence
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.ScalarLinearForcing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Gaussian self-similar reduction of the heterogeneous SIR model

Use the squared scale as the ODE coordinate. Its equation is polynomial in the state and the
continuous time coefficients. The compartments stay nonnegative and their total is conserved;
an integrating factor keeps the variance positive and bounds it on each finite time interval.
The compact exit criterion gives global existence; we then take the positive square root.
The Gaussian identities verify the density equation, Neumann condition, and infection
integral. The existence argument for continuous time coefficients is derived here.

## References

* [H. Berestycki, B. Desjardins, J. S. Weitz and J.-M. Oury, *Epidemic modeling with heterogeneity
  and social diffusion* (§2.3, Eq. (11); §4, Eqs. (26)–(27),
  pp. 28–31)][berestycki2023socialdiffusion].
-/

@[expose] public section

namespace WantedExt.Biology.HeterogeneousSIRSelfSimilarWanted

open MeasureTheory Set Filter Metric
open scoped Topology

/-- The self-similar profile `φ(A) = √(2/π) e^{-A²/2}`. -/
noncomputable def gaussProfile (A : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.exp (-(A ^ 2 / 2))

/-- The self-similar ansatz `S(t, a) = S(t) / λ(t) * φ(a / λ(t))`. -/
noncomputable def selfSimilarDensity (S lam : ℝ → ℝ) (t a : ℝ) : ℝ :=
  S t / lam t * gaussProfile (a / lam t)

/-- The population-average transmission rate `β̄(t) = β₀ + β₁ λ(t)²`. -/
noncomputable def meanTransmission (β₀ β₁ : ℝ) (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  β₀ + β₁ * lam t ^ 2

/-- `(S, λ, I, R)` solves the self-similar ODE system with baseline transmission `β₀`,
heterogeneity coefficient `β₁`, removal rate `γ` and population size `N`, background drift
rate `μ₀` and diffusion coefficient `D`: `S' = -S I β̄ / N`,
`λ' = -I β₁ λ³ / N - μ₀ λ + D / λ`, `I' = S I β̄ / N - γ I`, `R' = γ I`, where
`β̄ = β₀ + β₁ λ²`, for all times `t ≥ 0` (derivatives in the sense of `HasDerivAt`). -/
structure IsSelfSimilarODE (β₀ β₁ γ N : ℝ) (μ₀ D : ℝ → ℝ)
    (S lam I R : ℝ → ℝ) : Prop where
  /-- Total susceptibles are infected at rate `S I β̄ / N`. -/
  hasDerivAt_total : ∀ t, 0 ≤ t →
    HasDerivAt S (-(S t * I t * (β₀ + β₁ * lam t ^ 2) / N)) t
  /-- The trait scale is depleted by the epidemic, relaxed by the drift and replenished
  by diffusion. -/
  hasDerivAt_scale : ∀ t, 0 ≤ t →
    HasDerivAt lam (-(I t * β₁ * lam t ^ 3 / N) - μ₀ t * lam t + D t / lam t) t
  /-- Infectives gain new infections and are removed at rate `γ`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I (S t * I t * (β₀ + β₁ * lam t ^ 2) / N - γ * I t) t
  /-- Removed individuals accumulate at rate `γ I`. -/
  hasDerivAt_removed : ∀ t, 0 ≤ t → HasDerivAt R (γ * I t) t

/-- `(Sd, I, R)` solves the heterogeneous SIR system with quadratic transmission
`β(a) = β₀ + β₁ a²`, removal rate `γ`, population size `N`, linear background drift
`μ_b(t, a) = -μ₀(t) a` and trait-independent diffusion `σ² / 2 = D(t)`: the density equation
`∂_t S = -β(a) I S / N + μ₀ S + μ₀ a ∂_a S + D ∂_a² S` on `a > 0`, the infected equation
with `∫ β(a) S(t, a) da` over `a > 0`, `R' = γ I`, and the Neumann boundary condition
`∂_a S = 0` at `a = 0`, for all times `t ≥ 0`. The trait derivatives `∂_a` and `∂_a²` are
`deriv`, which is `0` at points where the profile `Sd t` is not differentiable, and the Neumann
condition reads the two-sided `deriv (Sd t) 0`, which depends on the values of `Sd t` for
`a < 0`; no differentiability is required. -/
structure IsHeterogeneousSolution (β₀ β₁ γ N : ℝ) (μ₀ D : ℝ → ℝ)
    (Sd : ℝ → ℝ → ℝ) (I R : ℝ → ℝ) : Prop where
  /-- The susceptible density satisfies the Fokker–Planck equation with epidemic
  depletion. -/
  hasDerivAt_density : ∀ t, 0 ≤ t → ∀ a, 0 < a →
    HasDerivAt (fun s => Sd s a)
      (-((β₀ + β₁ * a ^ 2) * I t * Sd t a / N) + μ₀ t * Sd t a
        + μ₀ t * a * deriv (Sd t) a + D t * deriv (deriv (Sd t)) a) t
  /-- Infectives grow with the population-average transmission rate. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I
      (I t * ((∫ a in Set.Ioi (0 : ℝ), (β₀ + β₁ * a ^ 2) * Sd t a) / N - γ)) t
  /-- Removed individuals accumulate at rate `γ I`. -/
  hasDerivAt_removed : ∀ t, 0 ≤ t → HasDerivAt R (γ * I t) t
  /-- No-flux boundary condition at `a = 0`. -/
  boundary_neumann : ∀ t, 0 ≤ t → deriv (Sd t) 0 = 0

section Dynamics

open MathlibExt.Analysis.ODE.MaximalSolutionWanted (ode_maximal_solution_exit_compact)
open MathlibExt.Analysis.ODE.ScalarLinearForcing (pos_of_hasDerivAt_eq_mul_add_of_nonneg)
open MathlibExt.Biology.Epidemiology.SIR (eq_mul_exp_integral_of_hasDerivAt)

private abbrev State := Fin 4 → ℝ

private noncomputable def flux (β₀ β₁ N : ℝ) (x : State) : ℝ := x 0 * x 2 * (β₀ + β₁ * x 1) / N

private noncomputable def varianceField (β₁ N μ D : ℝ) (x : State) : ℝ :=
  (-(2 * x 2 * β₁ / N) * x 1 - 2 * μ) * x 1 + 2 * D

private noncomputable def squareField (β₀ β₁ γ N : ℝ) (p : (ℝ × ℝ) × State) : State :=
  ![-flux β₀ β₁ N p.2, varianceField β₁ N p.1.1 p.1.2 p.2,
    flux β₀ β₁ N p.2 - γ * p.2 2, γ * p.2 2]

private theorem squareField_smooth (β₀ β₁ γ N : ℝ) : ContDiff ℝ 1 (squareField β₀ β₁ γ N) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun p : (ℝ × ℝ) × State => -flux β₀ β₁ N p.2)
    unfold flux
    fun_prop
  · change ContDiff ℝ 1 (fun p : (ℝ × ℝ) × State => varianceField β₁ N p.1.1 p.1.2 p.2)
    unfold varianceField
    fun_prop
  · change ContDiff ℝ 1 (fun p : (ℝ × ℝ) × State => flux β₀ β₁ N p.2 - γ * p.2 2)
    unfold flux
    fun_prop
  · change ContDiff ℝ 1 (fun p : (ℝ × ℝ) × State => γ * p.2 2)
    fun_prop

private theorem exists_local_square (β₀ β₁ γ N : ℝ) (μ D : ℝ → ℝ)
    (hμ : Continuous μ) (hD : Continuous D) (x₀ : State) :
    ∃ J : Set ℝ, ∃ x : ℝ → State, x 0 = x₀ ∧ 0 ∈ J ∧
      (∀ t₁ ∈ J, ∀ t₂ ∈ J, Icc t₁ t₂ ⊆ J) ∧
      (∀ t ∈ J, HasDerivAt x (squareField β₀ β₁ γ N ((μ t, D t), x t)) t) ∧
      ∀ K : Set (ℝ × State), IsCompact K → ∃ c ∈ J, ∀ t ∈ J, c ≤ t → (t, x t) ∉ K := by
  let pack (p : ℝ × State) := ((μ p.1, D p.1), p.2)
  have hp : Continuous pack :=
    ((hμ.comp continuous_fst).prodMk (hD.comp continuous_fst)).prodMk continuous_snd
  have h := squareField_smooth β₀ β₁ γ N
  obtain ⟨J, x, hx₀, _, hJ₀, hJ, hx, hexit⟩ :=
    ode_maximal_solution_exit_compact univ (squareField β₀ β₁ γ N ∘ pack) 0 x₀ isOpen_univ
      (mem_univ _) (h.continuous.comp hp).continuousOn (by
        intro p _
        obtain ⟨C, hL⟩ := (h.contDiffOn (s := closedBall (pack p) 1)).exists_lipschitzOnWith
          one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
        refine ⟨C, pack ⁻¹' closedBall (pack p) 1,
          hp.continuousAt (closedBall_mem_nhds _ one_pos), ?_⟩
        intro t x y hx hy
        simpa only [Function.comp_apply, pack, dist_prod_same_left] using
          hL.dist_le_mul (pack (t, x)) hx.1 (pack (t, y)) hy.1)
  exact ⟨J, x, hx₀, hJ₀, hJ, fun t ht => (hx t ht).2,
    fun K hK => (hexit K hK (subset_univ _)).1⟩

private theorem parts_nonneg {β₀ β₁ γ N T : ℝ} {μ D : ℝ → ℝ} {x : ℝ → State}
    (hγ : 0 ≤ γ) (hS : 0 ≤ x 0 0) (hI : 0 ≤ x 0 2) (hR : 0 ≤ x 0 3)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt x (squareField β₀ β₁ γ N ((μ t, D t), x t)) t) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t 0 ∧ 0 ≤ x t 2 ∧ 0 ≤ x t 3 := by
  have hc (i : Fin 4) : ContinuousOn (fun t => x t i) (Icc 0 T) := fun t ht =>
    ((hasDerivAt_pi.mp (hd t ht)) i).continuousAt.continuousWithinAt
  have hSd : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => x s 0)
      (-(x t 2 * (β₀ + β₁ * x t 1) / N) * x t 0) t := by
    intro t ht
    convert hasDerivAt_pi.mp (hd t ht) 0 using 1
    simp only [squareField, Matrix.cons_val_zero, flux]
    ring
  have hId : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => x s 2)
      ((x t 0 * (β₀ + β₁ * x t 1) / N - γ) * x t 2) t := by
    intro t ht
    convert hasDerivAt_pi.mp (hd t ht) 2 using 1
    change _ = flux β₀ β₁ N (x t) - γ * x t 2
    unfold flux
    ring
  have hSc : ContinuousOn (fun t => -(x t 2 * (β₀ + β₁ * x t 1) / N)) (Icc 0 T) := by
    fun_prop (disch := exact hc _)
  have hIc : ContinuousOn (fun t => x t 0 * (β₀ + β₁ * x t 1) / N - γ) (Icc 0 T) := by
    fun_prop (disch := exact hc _)
  have hIn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ x t 2 := by
    rw [eq_mul_exp_integral_of_hasDerivAt hIc hId t ht]
    exact mul_nonneg hI (Real.exp_pos _).le
  intro t ht
  refine ⟨?_, hIn t ht, ?_⟩
  · rw [eq_mul_exp_integral_of_hasDerivAt hSc hSd t ht]
    exact mul_nonneg hS (Real.exp_pos _).le
  · have hmono : MonotoneOn (fun s => x s 3) (Icc 0 T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (hc 3)
        (f' := fun s => γ * x s 2) (fun s hs => by
          exact (hasDerivAt_pi.mp (hd s (interior_subset hs)) 3).hasDerivWithinAt)
        (fun s hs => mul_nonneg hγ (hIn s (interior_subset hs)))
    exact hR.trans (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

private theorem parts_total {β₀ β₁ γ N T : ℝ} {μ D : ℝ → ℝ} {x : ℝ → State}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt x (squareField β₀ β₁ γ N ((μ t, D t), x t)) t) :
    ∀ t ∈ Icc 0 T, x t 0 + x t 2 + x t 3 = x 0 0 + x 0 2 + x 0 3 := by
  have hder (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun u => x u 0 + x u 2 + x u 3) 0 s := by
    have h := hasDerivAt_pi.mp (hd s hs)
    convert (h 0 |>.add (h 2)).add (h 3) using 1
    change 0 = -flux β₀ β₁ N (x s) + (flux β₀ β₁ N (x s) - γ * x s 2) + γ * x s 2
    ring
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)

private theorem variance_pos {β₀ β₁ γ N T : ℝ} {μ D : ℝ → ℝ} {x : ℝ → State}
    (hT : 0 ≤ T) (hμ : Continuous μ) (hD : ∀ t ≥ 0, 0 ≤ D t) (hV : 0 < x 0 1)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt x (squareField β₀ β₁ γ N ((μ t, D t), x t)) t) :
    0 < x T 1 := by
  let g (t : ℝ) := -(2 * x t 2 * β₁ / N) * x t 1 - 2 * μ t
  have hc (i : Fin 4) : ContinuousOn (fun t => x t i) (Icc 0 T) := fun t ht =>
    ((hasDerivAt_pi.mp (hd t ht)) i).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Icc 0 T) := by dsimp only [g]; fun_prop (disch := exact hc _)
  obtain ⟨M, _, hM⟩ := (isCompact_Icc.image_of_continuousOn hg).isBounded.exists_pos_norm_le
  refine pos_of_hasDerivAt_eq_mul_add_of_nonneg (g := g) (h := fun t => 2 * D t) (K := M) hT
    (fun s hs => (hasDerivAt_pi.mp (hd s hs)) 1)
    (fun s hs _ => mul_nonneg (by norm_num) (hD s hs.1))
    (fun s hs _ => ?_) hV
  have hb := hM _ (mem_image_of_mem g hs)
  rw [Real.norm_eq_abs] at hb
  linarith [(abs_le.mp hb).1]

private theorem variance_upper {β₀ β₁ γ N t B : ℝ} {μ D : ℝ → ℝ} {x : ℝ → State}
    (ht : 0 ≤ t) (hN : 0 < N) (hβ₁ : 0 ≤ β₁)
    (hμ : ∀ s ∈ Icc 0 t, -B ≤ μ s) (hD : ∀ s ∈ Icc 0 t, D s ≤ B)
    (hn : ∀ s ∈ Icc 0 t, 0 ≤ x s 1 ∧ 0 ≤ x s 2)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt x (squareField β₀ β₁ γ N ((μ s, D s), x s)) s) :
    x t 1 ≤ (x 0 1 + 1) * Real.exp (2 * B * t) := by
  let v' (s : ℝ) := varianceField β₁ N (μ s) (D s) (x s)
  have hv (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (fun u => x u 1) (v' s) s :=
    hasDerivAt_pi.mp (hd s hs) 1
  have hle (s : ℝ) (hs : s ∈ Icc 0 t) : v' s ≤ 2 * B * (x s 1 + 1) := by
    have hb : 0 ≤ B + μ s := by linarith [hμ s hs]
    have hprod := mul_nonneg hb (hn s hs).1
    have hnon : 0 ≤ (2 * x s 2 * β₁ / N) * (x s 1) ^ 2 := by
      have hi := (hn s hs).2
      positivity
    dsimp only [v', varianceField]
    nlinarith [hD s hs]
  let F (s : ℝ) := Real.exp (-(2 * B) * s) * (x s 1 + 1)
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F
      (Real.exp (-(2 * B) * s) * (v' s - 2 * B * (x s 1 + 1))) s := by
    have hE : HasDerivAt (fun u => Real.exp (-(2 * B) * u))
        (Real.exp (-(2 * B) * s) * (-(2 * B))) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-(2 * B))).exp
    convert hE.mul ((hv s hs).add_const 1) using 1
    ring
  have hm : AntitoneOn F (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hle s (interior_subset hs))))
  have hh := hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [F, mul_zero, Real.exp_zero, one_mul] at hh
  have he : Real.exp (-(2 * B) * t) = (Real.exp (2 * B * t))⁻¹ := by rw [neg_mul, Real.exp_neg]
  rw [he, mul_comm ((Real.exp (2 * B * t))⁻¹), ← div_eq_mul_inv] at hh
  exact (le_add_of_nonneg_right zero_le_one).trans ((div_le_iff₀ (Real.exp_pos _)).mp hh)

private theorem susceptible_upper {β₀ β₁ γ N t : ℝ} {μ D : ℝ → ℝ} {x : ℝ → State}
    (ht : 0 ≤ t) (hN : 0 < N) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hs : ∀ s ∈ Icc 0 t, 0 ≤ x s 0 ∧ 0 ≤ x s 1 ∧ 0 ≤ x s 2)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt x (squareField β₀ β₁ γ N ((μ s, D s), x s)) s) :
    x t 0 ≤ x 0 0 := by
  have h (s : ℝ) (hm : s ∈ Icc 0 t) :
      HasDerivAt (fun u => x u 0) (-flux β₀ β₁ N (x s)) s := hasDerivAt_pi.mp (hd s hm) 0
  have ha : AntitoneOn (fun u => x u 0) (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hm => (h s hm).continuousAt.continuousWithinAt)
      (fun s hm => (h s (interior_subset hm)).hasDerivWithinAt) (fun s hm => by
        obtain ⟨hs₀, hs₁, hs₂⟩ := hs s (interior_subset hm)
        apply neg_nonpos.mpr
        unfold flux
        positivity)
  exact ha ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

end Dynamics

section GlobalExistence

private theorem exists_positive_scale {β₀ β₁ γ N : ℝ} {μ D : ℝ → ℝ}
    (hN : 0 < N) (hγ : 0 ≤ γ) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hD : ∀ t ≥ 0, 0 ≤ D t) (hμ : ContinuousOn μ (Ici 0)) (hDc : ContinuousOn D (Ici 0))
    {S₀ l₀ I₀ R₀ : ℝ} (hS₀ : 0 ≤ S₀) (hl₀ : 0 < l₀) (hI₀ : 0 ≤ I₀) (hR₀ : 0 ≤ R₀) :
    ∃ S l I R : ℝ → ℝ, S 0 = S₀ ∧ l 0 = l₀ ∧ I 0 = I₀ ∧ R 0 = R₀ ∧
      (∀ t ≥ 0, 0 < l t) ∧ IsSelfSimilarODE β₀ β₁ γ N μ D S l I R := by
  let μ' (s : ℝ) := μ (max s 0)
  let D' (s : ℝ) := D (max s 0)
  have hμ' : Continuous μ' := hμ.comp_continuous (continuous_id.max continuous_const)
    (fun s => le_max_right s 0)
  have hD' : Continuous D' := hDc.comp_continuous (continuous_id.max continuous_const)
    (fun s => le_max_right s 0)
  have hμeq (s : ℝ) (hs : 0 ≤ s) : μ' s = μ s := by simp [μ', max_eq_left hs]
  have hDeq (s : ℝ) (hs : 0 ≤ s) : D' s = D s := by simp [D', max_eq_left hs]
  have hDnon (s : ℝ) (hs : 0 ≤ s) : 0 ≤ D' s := hDeq s hs ▸ hD s hs
  obtain ⟨J, x, hx₀, hJ0, hJ, hx, hexit⟩ :=
    exists_local_square β₀ β₁ γ N μ' D' hμ' hD' ![S₀, l₀ ^ 2, I₀, R₀]
  have hS : x 0 0 = S₀ := by simp [hx₀]
  have hV : x 0 1 = l₀ ^ 2 := by simp [hx₀]
  have hI : x 0 2 = I₀ := by simp [hx₀]
  have hR : x 0 3 = R₀ := by simp [hx₀]
  have hd (t : ℝ) (ht : t ∈ J) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt x (squareField β₀ β₁ γ N ((μ' s, D' s), x s)) s := hx s (hJ 0 hJ0 t ht hs)
  have hparts (t : ℝ) (ht : t ∈ J) : ∀ s ∈ Icc 0 t, 0 ≤ x s 0 ∧ 0 ≤ x s 2 ∧ 0 ≤ x s 3 :=
    parts_nonneg hγ (hS ▸ hS₀) (hI ▸ hI₀) (hR ▸ hR₀) (hd t ht)
  have hpositive (t : ℝ) (ht : t ∈ J) (ht0 : 0 ≤ t) : 0 < x t 1 :=
    variance_pos ht0 hμ' hDnon (hV ▸ pow_pos hl₀ _) (hd t ht)
  have hglobal : Ici 0 ⊆ J := by
    intro T hT
    by_contra hnot
    obtain ⟨M, hM, hb⟩ := (isCompact_Icc.image_of_continuousOn
      ((hμ'.prodMk hD').continuousOn (s := Icc 0 T))).isBounded.exists_pos_norm_le
    have hm (s : ℝ) (hs : s ∈ Icc 0 T) : -M ≤ μ' s ∧ D' s ≤ M := by
      have h := hb _ (mem_image_of_mem (fun u => (μ' u, D' u)) hs)
      change ‖(μ' s, D' s)‖ ≤ M at h
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
      exact ⟨(abs_le.mp h.1).1, (abs_le.mp h.2).2⟩
    let U := (x 0 1 + 1) * Real.exp (2 * M * T)
    let C := x 0 0 + x 0 2 + x 0 3
    let b : State := ![x 0 0, U, C, C]
    obtain ⟨c, hc, hout⟩ := hexit (Icc 0 T ×ˢ Icc 0 b) (isCompact_Icc.prod isCompact_Icc)
    let t := max c 0
    have htJ : t ∈ J := by
      dsimp only [t]
      rcases max_choice c 0 with e | e <;> rw [e] <;> assumption
    have ht0 : 0 ≤ t := le_max_right _ _
    have htT : t ≤ T := by
      by_contra! hn
      exact hnot (hJ 0 hJ0 t htJ ⟨hT, hn.le⟩)
    have hn := hparts t htJ t ⟨ht0, le_rfl⟩
    have hs : x t 0 + x t 2 + x t 3 = C := parts_total (hd t htJ) t ⟨ht0, le_rfl⟩
    have hpos := hpositive t htJ ht0
    have hv : x t 1 ≤ U := by
      refine (variance_upper (B := M) ht0 hN hβ₁ ?_ ?_ ?_ (hd t htJ)).trans ?_
      · exact fun s hs => (hm s ⟨hs.1, hs.2.trans htT⟩).1
      · exact fun s hs => (hm s ⟨hs.1, hs.2.trans htT⟩).2
      · intro s hs
        exact ⟨(hpositive s (hJ 0 hJ0 t htJ hs) hs.1).le, (hparts t htJ s hs).2.1⟩
      · dsimp only [U]
        have hl : 0 ≤ x 0 1 + 1 := by rw [hV]; positivity
        gcongr
    refine hout t htJ (le_max_left _ _) ⟨⟨ht0, htT⟩, ?_, ?_⟩
    · intro i
      change 0 ≤ x t i
      fin_cases i
      · exact hn.1
      · exact hpos.le
      · exact hn.2.1
      · exact hn.2.2
    · intro i
      change x t i ≤ b i
      fin_cases i
      · apply susceptible_upper ht0 hN hβ₀ hβ₁ _ (hd t htJ)
        intro s hs
        have hp := hparts t htJ s hs
        exact ⟨hp.1, (hpositive s (hJ 0 hJ0 t htJ hs) hs.1).le, hp.2.1⟩
      · exact hv
      · change x t 2 ≤ C
        linarith [hn.1, hn.2.2]
      · change x t 3 ≤ C
        linarith [hn.1, hn.2.1]
  let l (t : ℝ) := √(x t 1)
  have hlpos (t : ℝ) (ht : 0 ≤ t) : 0 < l t := Real.sqrt_pos.2 (hpositive t (hglobal ht) ht)
  have hl2 (t : ℝ) (ht : 0 ≤ t) : l t ^ 2 = x t 1 :=
    Real.sq_sqrt (hpositive t (hglobal ht) ht).le
  refine ⟨(x · 0), l, (x · 2), (x · 3), hS, ?_, hI, hR, hlpos, ⟨?_, ?_, ?_, ?_⟩⟩
  · dsimp only [l]
    rw [hV, Real.sqrt_sq hl₀.le]
  · intro t ht
    rw [hl2 t ht]
    exact hasDerivAt_pi.mp (hx t (hglobal ht)) 0
  · intro t ht
    have hxV : HasDerivAt (fun s => x s 1) (varianceField β₁ N (μ' t) (D' t) (x t)) t :=
      hasDerivAt_pi.mp (hx t (hglobal ht)) 1
    convert hxV.sqrt (hpositive t (hglobal ht) ht).ne' using 1
    change _ = varianceField β₁ N (μ' t) (D' t) (x t) / (2 * l t)
    rw [varianceField, hμeq t ht, hDeq t ht, ← hl2 t ht]
    field_simp [(hlpos t ht).ne']
  · intro t ht
    rw [hl2 t ht]
    exact hasDerivAt_pi.mp (hx t (hglobal ht)) 2
  · exact fun t ht => hasDerivAt_pi.mp (hx t (hglobal ht)) 3

end GlobalExistence

section Gaussian

private noncomputable def halfKernel (x : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * x ^ 2)

private theorem halfKernel_deriv (x : ℝ) : HasDerivAt halfKernel (-x * halfKernel x) x := by
  have h : HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * u ^ 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))) using 1
    norm_num
    ring
  convert h.exp using 1
  · rfl
  · rw [halfKernel, mul_comm]

private theorem halfKernel_second :
    (∫ x in Ioi (0 : ℝ), x ^ 2 * halfKernel x) = ∫ x in Ioi (0 : ℝ), halfKernel x := by
  have h0 : IntegrableOn halfKernel (Ioi (0 : ℝ)) := by
    exact (integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))).integrableOn
  have h2 : IntegrableOn (fun x => x ^ 2 * halfKernel x) (Ioi (0 : ℝ)) := by
    simpa only [halfKernel, Real.rpow_two] using
      integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (s := 2) (by norm_num) (by norm_num)
  have hd (x : ℝ) (_hx : x ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun y => y * halfKernel y) (halfKernel x - x ^ 2 * halfKernel x) x := by
    convert (hasDerivAt_id' x).mul (halfKernel_deriv x) using 1
    ring
  have he : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : 0 < (1 / 2 : ℝ)))
  have hdec : Tendsto (fun x => x * halfKernel x) atTop (𝓝 0) := by
    simpa only [halfKernel, Real.rpow_one] using
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 2 : ℝ))
        (by norm_num) 1).trans_tendsto he
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' hd (h0.sub h2) hdec
  rw [integral_sub h0 h2, zero_mul, sub_zero, sub_eq_zero] at eq
  exact eq.symm

private theorem profile_eq (x : ℝ) : gaussProfile x = Real.sqrt (2 / Real.pi) * halfKernel x := by
  unfold gaussProfile halfKernel
  congr 2
  ring

private theorem profile_deriv (x : ℝ) : HasDerivAt gaussProfile (-x * gaussProfile x) x := by
  convert (halfKernel_deriv x).const_mul (Real.sqrt (2 / Real.pi)) using 1
  · exact funext profile_eq
  · rw [profile_eq]
    ring

private theorem profile_integrable : IntegrableOn gaussProfile (Ioi (0 : ℝ)) := by
  rw [show gaussProfile = _ from funext profile_eq]
  have h := integrable_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))
  exact h.integrableOn.const_mul _

private theorem moment_integrable :
    IntegrableOn (fun x => x ^ 2 * gaussProfile x) (Ioi (0 : ℝ)) := by
  simp_rw [IntegrableOn, profile_eq, halfKernel, mul_left_comm _ (Real.sqrt _)]
  exact (by
    simpa only [Real.rpow_two] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (s := 2) (by norm_num)
        (by norm_num)).const_mul (Real.sqrt (2 / Real.pi)))

private theorem profile_mass : (∫ x in Ioi (0 : ℝ), gaussProfile x) = 1 := by
  simp_rw [profile_eq, halfKernel]
  rw [integral_const_mul, integral_gaussian_Ioi, ← mul_div_assoc,
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 / Real.pi)]
  have hp : 2 / Real.pi * (Real.pi / (1 / 2)) = 4 := by field_simp [Real.pi_ne_zero]; ring
  rw [hp, ← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

private theorem profile_moment : (∫ x in Ioi (0 : ℝ), x ^ 2 * gaussProfile x) = 1 := by
  rw [← profile_mass]
  simp_rw [profile_eq, mul_left_comm _ (Real.sqrt _)]
  rw [integral_const_mul, integral_const_mul, halfKernel_second]

private theorem transmission_integral (β₀ β₁ : ℝ) {S l : ℝ → ℝ} {t : ℝ} (hl : 0 < l t) :
    (∫ a in Ioi (0 : ℝ), (β₀ + β₁ * a ^ 2) * selfSimilarDensity S l t a) =
      S t * (β₀ + β₁ * l t ^ 2) := by
  let f (x : ℝ) := (β₀ + (β₁ * l t ^ 2) * x ^ 2) * gaussProfile x
  have hfun (a : ℝ) : (β₀ + β₁ * a ^ 2) * selfSimilarDensity S l t a =
      (S t / l t) * f (a * (l t)⁻¹) := by
    dsimp only [f, selfSimilarDensity]
    rw [← div_eq_mul_inv]
    field_simp [hl.ne']
  simp_rw [hfun]
  rw [integral_const_mul, integral_comp_mul_right_Ioi f 0 (inv_pos.mpr hl)]
  simp only [zero_mul, inv_inv, smul_eq_mul]
  have hf (a : ℝ) : f a = β₀ * gaussProfile a + (β₁ * l t ^ 2) * (a ^ 2 * gaussProfile a) := by
    dsimp only [f]
    ring
  simp_rw [hf]
  rw [integral_add (profile_integrable.const_mul _) (moment_integrable.const_mul _),
    integral_const_mul, integral_const_mul, profile_mass, profile_moment, mul_one, mul_one]
  field_simp [hl.ne']

private theorem density_trait_deriv {S l : ℝ → ℝ} {t : ℝ} (hl : l t ≠ 0) (a : ℝ) :
    HasDerivAt (selfSimilarDensity S l t) (-(a / l t ^ 2) * selfSimilarDensity S l t a) a := by
  have h := ((profile_deriv (a / l t)).comp a ((hasDerivAt_id' a).div_const (l t))).const_mul
    (S t / l t)
  convert h using 1
  · rfl
  · unfold selfSimilarDensity
    field_simp [hl]

private theorem density_trait_second {S l : ℝ → ℝ} {t : ℝ} (hl : l t ≠ 0) (a : ℝ) :
    deriv (deriv (selfSimilarDensity S l t)) a =
      (a ^ 2 / l t ^ 4 - 1 / l t ^ 2) * selfSimilarDensity S l t a := by
  have he : deriv (selfSimilarDensity S l t) =
      fun x => -(x / l t ^ 2) * selfSimilarDensity S l t x :=
    funext fun x => (density_trait_deriv hl x).deriv
  rw [he]
  have h := (((hasDerivAt_id' a).div_const (l t ^ 2)).neg).mul (density_trait_deriv (S := S) hl a)
  change deriv ((-fun x : ℝ => x / l t ^ 2) * selfSimilarDensity S l t) a = _
  rw [h.deriv]
  change -(1 / l t ^ 2) * selfSimilarDensity S l t a +
    (-(a / l t ^ 2)) * (-(a / l t ^ 2) * selfSimilarDensity S l t a) = _
  field_simp [hl]
  ring

private theorem density_time_deriv {β₀ β₁ γ N : ℝ} {μ D S l I R : ℝ → ℝ}
    (hN : N ≠ 0) (h : IsSelfSimilarODE β₀ β₁ γ N μ D S l I R) {t : ℝ}
    (ht : 0 ≤ t) (hl : l t ≠ 0) (a : ℝ) : HasDerivAt (fun s => selfSimilarDensity S l s a)
      (-((β₀ + β₁ * a ^ 2) * I t * selfSimilarDensity S l t a / N)
        + μ t * selfSimilarDensity S l t a
        + μ t * a * deriv (selfSimilarDensity S l t) a
        + D t * deriv (deriv (selfSimilarDensity S l t)) a) t := by
  rw [(density_trait_deriv hl a).deriv, density_trait_second hl a]
  have hS := h.hasDerivAt_total t ht
  have hL := h.hasDerivAt_scale t ht
  have hA := (hasDerivAt_const t a).div hL hl
  have hP := (profile_deriv (a / l t)).comp t hA
  convert (hS.div hL hl).mul hP using 1
  · rfl
  · simp only [selfSimilarDensity, Function.comp_apply, Pi.div_apply, zero_mul, zero_sub]
    field_simp [hN, hl]
    ring

end Gaussian

/-- **Gaussian self-similar reduction of the heterogeneous SIR model (existence form).** Assume the
diffusion satisfies `σ² / 2 = D(t) ≥ 0` independently of the trait `a`, the transmission rate is
quadratic, `β(a) = β₀ + β₁ a²` with `β₀, β₁ ≥ 0`, and the background drift is linear,
`μ_b(t, a) = -μ₀(t) a`. Then, for every
admissible initial state — compartment values `S0, I0, R0 ≥ 0` and a positive initial Gaussian scale
`lam0 > 0` — there exist trajectories `(S, λ, I, R)` matching those values, with `λ > 0` on
`[0, ∞)`, that solve the self-similar ODE system (`IsSelfSimilarODE`): the ansatz
`S(t, a) = S(t) / λ(t) * φ(a / λ(t))` with `φ(A) = √(2/π) e^{-A²/2}` then satisfies the density
equation, the infected equation with `∫ β(a) S(t, a) da = S (β₀ + β₁ λ²)`, and the Neumann boundary
condition (`IsHeterogeneousSolution`). The population-average transmission rate
`β̄(t) = β₀ + β₁ λ(t)²` satisfies `β̄' = -2I/N (β̄ - β₀)² - 2μ₀ (β̄ - β₀) + 2Dβ₁`, and when
`β₁ = 0`, or when `β̄(0) = β₀` and `D = 0`, `(S, I, R)` is a classical SIR solution (`IsSolution`
with `β₀`). The hypotheses are `N > 0`, `γ > 0`, `D ≥ 0` (that is, `D = σ² / 2`), the continuity of
`μ₀` and `D` on `[0, ∞)` (the source works with smooth coefficients) and the nonnegativity of the
initial compartments; the coefficient boundary condition `μ_b - ½ ∂_a σ² = 0` holds identically
under the specializations.

Source: H. Berestycki, B. Desjardins, J. S. Weitz and J.-M. Oury, "Epidemic modeling with
heterogeneity and social diffusion", Journal of Mathematical Biology 86 (2023), article 60,
sections 2.3 and 4, Equations (11), (26) and (27),
https://doi.org/10.1007/s00285-022-01861-w. -/
public theorem gaussian_self_similar_reduction
    {β₀ β₁ γ N : ℝ} {μ₀ D : ℝ → ℝ}
    (hN : 0 < N) (hγ : 0 < γ) (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hD : ∀ t, 0 ≤ t → 0 ≤ D t)
    (hμ₀ : ContinuousOn μ₀ (Set.Ici 0))
    (hDc : ContinuousOn D (Set.Ici 0))
    (S0 lam0 I0 R0 : ℝ) (hS0 : 0 ≤ S0) (hlam0 : 0 < lam0) (hI0 : 0 ≤ I0)
    (hR0 : 0 ≤ R0) :
    ∃ S lam I R : ℝ → ℝ,
      S 0 = S0 ∧
      lam 0 = lam0 ∧
      I 0 = I0 ∧
      R 0 = R0 ∧
      (∀ t, 0 ≤ t → 0 < lam t) ∧
      IsSelfSimilarODE β₀ β₁ γ N μ₀ D S lam I R ∧
      IsHeterogeneousSolution β₀ β₁ γ N μ₀ D (selfSimilarDensity S lam) I R ∧
      (∀ t, 0 ≤ t → HasDerivAt (meanTransmission β₀ β₁ lam)
        (-(2 * I t / N) * (meanTransmission β₀ β₁ lam t - β₀) ^ 2
          - 2 * μ₀ t * (meanTransmission β₀ β₁ lam t - β₀) + 2 * D t * β₁) t) ∧
      ((β₁ = 0 ∨ (meanTransmission β₀ β₁ lam 0 = β₀ ∧ ∀ t, 0 ≤ t → D t = 0)) →
        MathlibExt.Biology.Epidemiology.SIR.IsSolution β₀ γ N S I R) := by
  obtain ⟨S, lam, I, R, hS, hlam, hI, hR, hpos, hODE⟩ :=
    exists_positive_scale hN hγ.le hβ₀ hβ₁ hD hμ₀ hDc hS0 hlam0 hI0 hR0
  refine ⟨S, lam, I, R, hS, hlam, hI, hR, hpos, hODE, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun t ht a _ => density_time_deriv hN.ne' hODE ht (hpos t ht).ne' a
  · intro t ht
    rw [transmission_integral β₀ β₁ (hpos t ht)]
    convert hODE.hasDerivAt_infected t ht using 1
    ring
  · exact hODE.hasDerivAt_removed
  · intro t ht
    rw [(density_trait_deriv (S := S) (hpos t ht).ne' 0).deriv]
    simp
  · intro t ht
    convert ((hODE.hasDerivAt_scale t ht).pow 2 |>.const_mul β₁).const_add β₀ using 1
    · rfl
    · unfold meanTransmission
      field_simp [hN.ne', (hpos t ht).ne']
      ring
  · intro h
    have hz : β₁ = 0 := by
      rcases h with hz | ⟨hb, _⟩
      · exact hz
      · have hm : β₁ * lam 0 ^ 2 = 0 := by
          unfold meanTransmission at hb
          linarith
        exact (mul_eq_zero.mp hm).resolve_right (pow_ne_zero _ (hpos 0 le_rfl).ne')
    refine ⟨?_, ?_, hODE.hasDerivAt_removed⟩
    · intro t ht
      convert hODE.hasDerivAt_total t ht using 1
      rw [hz]
      ring
    · intro t ht
      convert hODE.hasDerivAt_infected t ht using 1
      rw [hz]
      ring

end WantedExt.Biology.HeterogeneousSIRSelfSimilarWanted
