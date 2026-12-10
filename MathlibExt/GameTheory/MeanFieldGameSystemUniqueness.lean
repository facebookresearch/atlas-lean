/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MeanFieldGameSystem
import MathlibExt.GameTheory.MeanFieldEquilibrium
import MathlibExt.Probability.Diffusion.KolmogorovEquations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Uniqueness for the second-order mean field game system

The uniqueness theorem of Lasry and Lions (C. R. Acad. Sci. Paris, Sér. I 343 (2006),
Théorème 3.1, there for smooth periodic solutions) for the mean field game system
`-∂ₜu - Δu + |Du|²/2 = F(x, m(t))`, `∂ₜm - Δm - div(m Du) = 0`, `m(0) = m₀`,
`u(x, T) = G(x, m(T))` on `ℝᵈ × [0, T]` (`IsMFGClassicalSolution`), in the setting of
Cardaliaguet's notes (his Theorem 3.6): under his assumptions 1–3 (`F` and `G` bounded and
Lipschitz in `(x, ν)`, for the distance `W₁` on measures, and `m₀` a Hölder continuous
probability density with finite second moment), the strict monotonicity condition (17) on `F`
and the monotonicity condition (18) on `G`, two classical solutions with bounded `u` and bounded
`Du` coincide. The bounds on `u` and `Du` are derived here: his Theorem 3.6 assumes none.

The proof is the duality argument of Cardaliaguet's proof of his Theorem 3.6, run with smooth
spatial cutoffs `φ_R` (`MathlibExt.Probability.FokkerPlanck.exists_cutoff`). For
`Φ_R(t) = ∫ φ_R (u₁ - u₂)(m₁ - m₂) dx`, the time derivative is computed under the integral, the
Fokker–Planck equations are integrated by parts against `φ_R (u₁ - u₂)`
(`MathlibExt.Probability.FokkerPlanck.integral_mul_fokkerPlanckOp`), and the Laplacians of the
Hamilton–Jacobi–Bellman equations cancel pointwise. Pointwise, the Lasry–Lions identity
(`MathlibExt.GameTheory.MeanFieldEquilibrium.lasryLions_identity`, in each coordinate) leaves
`-(m₁ + m₂)/2 |Du₁ - Du₂|² ≤ 0`, and the terms carrying derivatives of `φ_R` are `O(1/R)`
because `u` and `Du` are bounded and `m(·, t)` has mass `1`. Letting `R → ∞` gives
`∫₀ᵀ ∫ (F(x, m₁) - F(x, m₂)) d(m₁ - m₂) dt ≤ -∫ (G(x, m₁(T)) - G(x, m₂(T))) d(m₁(T) - m₂(T)) ≤ 0`,
so `m₁(t) = m₂(t)` for almost every `t`, hence for all `t` by continuity. Then `u₁ - u₂` solves
a linear backward equation with bounded drift and final value `0`, and the maximum principle
`MathlibExt.Probability.FokkerPlanck.le_zero_of_backwardKolmogorov` gives `u₁ = u₂`.

## Main results

* `isMFGClassicalSolution_unique`: under Cardaliaguet's assumptions 1–3 and the monotonicity
  conditions (17) and (18), two classical solutions with bounded `u` and bounded `Du` coincide on
  `ℝᵈ × [0, T]`.

## Satisfiability

For `d ≥ 1` the hypotheses hold together, for example, with `F(x, ν) = ∫ ρ(x - y) dν(y)` for a
Gaussian `ρ`, `G = 0` and a Gaussian density `m₀`: `F` is bounded, Lipschitz in `x` and
`W₁`-Lipschitz in `ν` (Kantorovich–Rubinstein, `ρ` being Lipschitz); (17) holds since
`∫∫ ρ(x - y) d(ν₁ - ν₂)(x) d(ν₁ - ν₂)(y)` is, up to a positive constant, `∫ ρ̂ |ν̂₁ - ν̂₂|² > 0`
for `ν₁ ≠ ν₂` (`ρ̂ > 0`); (18) is trivial. The proof of Cardaliaguet's Theorem 3.1 constructs a
solution with `u` and `m` in his Hölder class `C^{2+α}`, so with `∂ₜ`, `D` and `D²` continuous
in `(x, t)`, and with `|u| ≤ (1 + T) C₀` and `|Du| ≤ C₀`. This example is argued, not
formalised: the formal witness of the hypotheses in `MathlibExtTest.GameTheory.MeanFieldGameSystem`
is in dimension `d = 0`, where (17) is vacuous because there is a single probability measure.

## References

* J.-M. Lasry and P.-L. Lions, *Jeux à champ moyen. II – Horizon fini et contrôle optimal*,
  C. R. Acad. Sci. Paris, Sér. I 343 (2006) 679–684, system (1)–(2) (p. 680) and §3
  (condition (9) and Théorème 3.1, p. 682, and its proof, pp. 682–683).
* P. Cardaliaguet, *Notes on Mean Field Games (from P.-L. Lions' lectures at Collège de France)*,
  version of 27 September 2013, §3 (system (8), assumptions 1–3 before Theorem 3.1, conditions
  (17)–(18), Theorem 3.6 and its proof).
* J.-M. Lasry and P.-L. Lions, *Mean field games*, Japan. J. Math. 2 (2007) 229–260: the authors'
  full account (not read here).
-/

@[expose] public section

open _root_.MeasureTheory Set Filter Topology
open scoped Interval
open MathlibExt.Probability.FokkerPlanck MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace MathlibExt.GameTheory.MeanFieldGameSystem

variable {d : ℕ}

section Helpers

variable {F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ} {m₀ : (Fin d → ℝ) → ℝ}
  {T : ℝ} {u m : (Fin d → ℝ) → ℝ → ℝ} {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)}

private theorem continuous_slice {w : (Fin d → ℝ) → ℝ → ℝ} {s : Set ℝ}
    (hw : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => w q.1 q.2) (univ ×ˢ s)) {t : ℝ}
    (ht : t ∈ s) : Continuous fun x => w x t :=
  hw.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨mem_univ _, ht⟩

private theorem continuousOn_time_slice {w : (Fin d → ℝ) → ℝ → ℝ} {s : Set ℝ}
    (hw : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => w q.1 q.2) (univ ×ˢ s)) (x : Fin d → ℝ) :
    ContinuousOn (fun t => w x t) s :=
  hw.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨mem_univ _, ht⟩

private theorem integral_eq_integral_mul_density (h : IsMFGClassicalSolution F G m₀ T u m μ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (f : (Fin d → ℝ) → ℝ) :
    ∫ x, f x ∂(μ t : Measure (Fin d → ℝ)) = ∫ x, f x * m x t := by
  obtain ⟨-, hmc, -, -, -, -, hdens, -⟩ := h
  rw [(hdens t ht).2.1, integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (m x t))
    (ENNReal.measurable_ofReal.comp (continuous_slice hmc ht).measurable)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal ((hdens t ht).1 x), smul_eq_mul, mul_comm]

private theorem integrable_density (h : IsMFGClassicalSolution F G m₀ T u m μ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Integrable fun x => m x t := by
  obtain ⟨-, hmc, -, -, -, -, hdens, -⟩ := h
  refine ⟨(continuous_slice hmc ht).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hdens t ht).1)]
  have e : ∫⁻ x, ENNReal.ofReal (m x t) = (μ t : Measure (Fin d → ℝ)) univ := by
    rw [(hdens t ht).2.1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [e, measure_univ]
  exact ENNReal.one_lt_top

private theorem integral_density (h : IsMFGClassicalSolution F G m₀ T u m μ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∫ x, m x t = 1 := by
  have := integral_eq_integral_mul_density h ht fun _ => 1
  simpa using this.symm

private theorem density_nonneg (h : IsMFGClassicalSolution F G m₀ T u m μ) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Fin d → ℝ) : 0 ≤ m x t :=
  (h.2.2.2.2.2.2.1 t ht).1 x

private theorem moment (h : IsMFGClassicalSolution F G m₀ T u m μ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun y => ‖y‖) (μ t : Measure (Fin d → ℝ)) :=
  (h.2.2.2.2.2.2.1 t ht).2.2

/-- The coupling `(x, t) ↦ F(x, μ t)` is continuous on `ℝᵈ × (0, T)`: by the
Hamilton–Jacobi–Bellman equation it is a combination of `∂ₜu`, `Du` and `D²u`. -/
private theorem continuousOn_coupling (h : IsMFGClassicalSolution F G m₀ T u m μ) :
    ContinuousOn (fun q : (Fin d → ℝ) × ℝ => F q.1 (μ q.2)) (univ ×ˢ Ioo 0 T) := by
  obtain ⟨-, -, hC2, -, ⟨hut, hDu, hD2u⟩, -, -, hHJB, -⟩ := h
  have hgrad : ∀ i, ContinuousOn
      (fun q : (Fin d → ℝ) × ℝ => grad (fun y => u y q.2) q.1 i) (univ ×ˢ Ioo 0 T) :=
    fun i => hDu.clm_apply continuousOn_const
  have hlap : ContinuousOn
      (fun q : (Fin d → ℝ) × ℝ => divergence (grad fun y => u y q.2) q.1) (univ ×ˢ Ioo 0 T) := by
    refine (continuousOn_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      (hD2u.clm_apply (continuousOn_const (c := (Pi.single i 1 : Fin d → ℝ)))).clm_apply
        (continuousOn_const (c := (Pi.single i 1 : Fin d → ℝ)))).congr fun q hq => ?_
    simp only [divergence, grad]
    exact Finset.sum_congr rfl fun i _ =>
      pderiv_pderiv_eq_fderiv_fderiv ((hC2 q.2 hq.2).1.contDiffAt) i
  refine ((hut.neg.sub hlap).add ((continuousOn_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
    (hgrad i).pow 2).div_const 2)).congr fun q hq => ?_
  exact (hHJB q.2 hq.2 q.1).symm

/-- A function and its first and pure second partial derivatives vanish off its support. -/
private theorem vanish_of_notMem_tsupport {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hx : x ∉ tsupport f) :
    f x = 0 ∧ (∀ i, pderiv i f x = 0) ∧ ∀ i, pderiv i (fun y => pderiv i f y) x = 0 := by
  have h0 : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have h1 : ∀ i, (fun y => pderiv i f y) =ᶠ[𝓝 x] fun _ => 0 := fun i => by
    filter_upwards [h0.eventually_nhds] with y hy
    have hy' : f =ᶠ[𝓝 y] fun _ => 0 := hy
    rw [pderiv, hy'.fderiv_eq]
    simp
  refine ⟨h0.eq_of_nhds, fun i => ?_, fun i => ?_⟩
  · rw [pderiv, h0.fderiv_eq]
    simp
  · rw [pderiv, (h1 i).fderiv_eq]
    simp

private theorem integrable_of_vanish {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hg : HasCompactSupport g) (h : ∀ x, x ∉ tsupport g → f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hg h)

private theorem mul_le_of_abs_le {x y c₁ c₂ : ℝ} (hx : |x| ≤ c₁) (hy : |y| ≤ c₂) :
    x * y ≤ c₁ * c₂ :=
  (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

/-- The terms of the duality computation that carry derivatives of the cutoff. -/
private theorem error_term_le {g f ub dp p₁ p₂ M₁ M₂ a a' B : ℝ} (hg : |g| ≤ a')
    (hf : |f| ≤ a) (hub : |ub| ≤ 2 * B) (hdp : |dp| ≤ 2 * B) (hp₁ : |p₁| ≤ B) (hp₂ : |p₂| ≤ B)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    (g * ub + 2 * f * dp) * (M₁ - M₂) - f * ub * (p₁ * M₁ - p₂ * M₂) ≤
      (2 * B * a' + 4 * B * a + 2 * B ^ 2 * a) * (M₁ + M₂) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hf
  have hM : |M₁ - M₂| ≤ M₁ + M₂ := by
    rw [abs_le]
    constructor <;> linarith
  have hpM : |p₁ * M₁ - p₂ * M₂| ≤ B * (M₁ + M₂) := by
    have h1 : |p₁ * M₁| ≤ B * M₁ := by
      rw [abs_mul, abs_of_nonneg hM₁]
      exact mul_le_mul_of_nonneg_right hp₁ hM₁
    have h2 : |p₂ * M₂| ≤ B * M₂ := by
      rw [abs_mul, abs_of_nonneg hM₂]
      exact mul_le_mul_of_nonneg_right hp₂ hM₂
    calc |p₁ * M₁ - p₂ * M₂| ≤ |p₁ * M₁| + |p₂ * M₂| := abs_sub _ _
      _ ≤ B * M₁ + B * M₂ := add_le_add h1 h2
      _ = B * (M₁ + M₂) := by ring
  have hgu : |g * ub| ≤ a' * (2 * B) := by
    rw [abs_mul]
    exact mul_le_mul hg hub (abs_nonneg _) ((abs_nonneg _).trans hg)
  have hfd : |2 * f * dp| ≤ 2 * a * (2 * B) := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf zero_le_two) hdp (abs_nonneg _)
      (by positivity)
  have hfu : |-(f * ub)| ≤ a * (2 * B) := by
    rw [abs_neg, abs_mul]
    exact mul_le_mul hf hub (abs_nonneg _) ha
  have t1 := mul_le_of_abs_le hgu hM
  have t2 := mul_le_of_abs_le hfd hM
  have t3 := mul_le_of_abs_le hfu hpM
  calc (g * ub + 2 * f * dp) * (M₁ - M₂) - f * ub * (p₁ * M₁ - p₂ * M₂)
      = g * ub * (M₁ - M₂) + 2 * f * dp * (M₁ - M₂) + -(f * ub) * (p₁ * M₁ - p₂ * M₂) := by
        ring
    _ ≤ a' * (2 * B) * (M₁ + M₂) + 2 * a * (2 * B) * (M₁ + M₂) +
        a * (2 * B) * (B * (M₁ + M₂)) := add_le_add (add_le_add t1 t2) t3
    _ = (2 * B * a' + 4 * B * a + 2 * B ^ 2 * a) * (M₁ + M₂) := by ring

end Helpers

section TwoSolutions

variable {F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ} {m₀ : (Fin d → ℝ) → ℝ}
  {T : ℝ} {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ} {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}

/-- **The duality inequality at a fixed time.** For a cutoff `φ ≥ 0` with `|∂ᵢφ| ≤ a` and
`|∂ᵢ∂ᵢφ| ≤ a'`, `∫ φ ∂ₜ((u₁ - u₂)(m₁ - m₂)) ≤ -∫ φ (m₁ - m₂)(F(·, μ₁) - F(·, μ₂)) + O(a + a')`. -/
private theorem duality_le (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) {B : ℝ}
    (hB₁ : ∀ x, (∀ t ∈ Icc 0 T, |u₁ x t| ≤ B) ∧ ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₁ y t) x‖ ≤ B)
    (hB₂ : ∀ x, (∀ t ∈ Icc 0 T, |u₂ x t| ≤ B) ∧ ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₂ y t) x‖ ≤ B)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {a a' : ℝ} (ha : ∀ i x, |pderiv i φ x| ≤ a)
    (ha' : ∀ i x, |pderiv i (fun y => pderiv i φ y) x| ≤ a') {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∫ x, φ x * ((deriv (u₁ x) t - deriv (u₂ x) t) * (m₁ x t - m₂ x t) +
        (u₁ x t - u₂ x t) * (deriv (m₁ x) t - deriv (m₂ x) t)) ≤
      -(∫ x, φ x * ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))) +
        2 * (d * (2 * B * a' + 4 * B * a + 2 * B ^ 2 * a)) := by
  have htc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  obtain ⟨-, -, hC2₁, -, ⟨hu₁t, -, -⟩, ⟨hm₁t, -, -⟩, -, hHJB₁, hFP₁, -⟩ := id h₁
  obtain ⟨-, -, hC2₂, -, ⟨hu₂t, -, -⟩, ⟨hm₂t, -, -⟩, -, hHJB₂, hFP₂, -⟩ := id h₂
  set K₁ : ℝ := 2 * B * a' + 4 * B * a + 2 * B ^ 2 * a with hK₁
  set U₁ : (Fin d → ℝ) → ℝ := fun y => u₁ y t with hU₁_def
  set U₂ : (Fin d → ℝ) → ℝ := fun y => u₂ y t with hU₂_def
  set M₁ : (Fin d → ℝ) → ℝ := fun y => m₁ y t with hM₁_def
  set M₂ : (Fin d → ℝ) → ℝ := fun y => m₂ y t with hM₂_def
  have hU₁ : ContDiff ℝ 2 U₁ := (hC2₁ t ht).1
  have hU₂ : ContDiff ℝ 2 U₂ := (hC2₂ t ht).1
  have hM₁ : ContDiff ℝ 2 M₁ := (hC2₁ t ht).2
  have hM₂ : ContDiff ℝ 2 M₂ := (hC2₂ t ht).2
  have hū : ContDiff ℝ 2 fun y => U₁ y - U₂ y := hU₁.sub hU₂
  set ψ : (Fin d → ℝ) → ℝ := fun y => φ y * (U₁ y - U₂ y) with hψ_def
  have hψ : ContDiff ℝ 2 ψ := hφ.mul hū
  have hψc : HasCompactSupport ψ := hφc.mul_right
  have hgr : ∀ {U : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 U → ContDiff ℝ 1 fun y => -grad U y :=
    fun hU => (contDiff_pi.2 fun i => contDiff_pderiv (k := 1) hU i).neg
  have hD₁ := integral_mul_fokkerPlanckOp 1 hψ hψc hM₁ (hgr hU₁)
  have hD₂ := integral_mul_fokkerPlanckOp 1 hψ hψc hM₂ (hgr hU₂)
  -- continuity of the ingredients at time `t`
  have cu₁ : Continuous fun x => deriv (u₁ x) t := continuous_slice hu₁t ht
  have cu₂ : Continuous fun x => deriv (u₂ x) t := continuous_slice hu₂t ht
  have cm₁ : Continuous fun x => deriv (m₁ x) t := continuous_slice hm₁t ht
  have cm₂ : Continuous fun x => deriv (m₂ x) t := continuous_slice hm₂t ht
  have cF₁ : Continuous fun x => F x (μ₁ t) :=
    continuous_slice (w := fun x t => F x (μ₁ t)) (continuousOn_coupling h₁) ht
  have cF₂ : Continuous fun x => F x (μ₂ t) :=
    continuous_slice (w := fun x t => F x (μ₂ t)) (continuousOn_coupling h₂) ht
  have cd1 : ∀ {U : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 U → ∀ i, Continuous fun y => pderiv i U y :=
    fun hU i => (contDiff_pderiv (k := 1) hU i).continuous
  have cd2 : ∀ {U : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 U → ∀ i,
      Continuous fun y => pderiv i (fun z => pderiv i U z) y :=
    fun hU i => (contDiff_pderiv (k := 0) (contDiff_pderiv (k := 1) hU i) i).continuous
  -- vanishing off the support of `φ`
  have vψ : ∀ x, x ∉ tsupport φ → x ∉ tsupport ψ := fun x hx hx' =>
    hx (tsupport_mul_subset_left hx')
  -- the integrands
  set A : (Fin d → ℝ) → ℝ := fun x =>
    φ x * ((deriv (u₁ x) t - deriv (u₂ x) t) * (M₁ x - M₂ x)) with hA_def
  set L₁ : (Fin d → ℝ) → ℝ := fun x =>
    (1 * divergence (grad ψ) x + ∑ i, (-grad U₁ x) i * pderiv i ψ x) * M₁ x with hL₁_def
  set L₂ : (Fin d → ℝ) → ℝ := fun x =>
    (1 * divergence (grad ψ) x + ∑ i, (-grad U₂ x) i * pderiv i ψ x) * M₂ x with hL₂_def
  have cdiv : Continuous fun x => divergence (grad ψ) x := by
    simp only [divergence, grad]
    exact continuous_finsetSum _ fun i _ => cd2 hψ i
  have iA : Integrable A := integrable_of_vanish
    (by simp only [hA_def]; exact (hφ.continuous.mul ((cu₁.sub cu₂).mul
      (hM₁.continuous.sub hM₂.continuous)))) hφc
    (fun x hx => by simp [hA_def, image_eq_zero_of_notMem_tsupport hx])
  have iL : ∀ {U M : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 U → Continuous M →
      Integrable fun x => (1 * divergence (grad ψ) x + ∑ i, (-grad U x) i * pderiv i ψ x) * M x :=
    fun hU hM => integrable_of_vanish
      ((continuous_const.mul cdiv).add (continuous_finsetSum _ fun i _ =>
        (cd1 hU i).neg.mul (cd1 hψ i)) |>.mul hM) hφc fun x hx => by
        obtain ⟨-, h1, h2⟩ := vanish_of_notMem_tsupport (vψ x hx)
        simp [divergence, grad, h1, h2]
  have iψ : ∀ {w : (Fin d → ℝ) → ℝ}, Continuous w → Integrable fun x => ψ x * w x :=
    fun hw => integrable_of_vanish ((hψ.continuous).mul hw) hφc fun x hx => by
      simp [hψ_def, image_eq_zero_of_notMem_tsupport hx]
  have iR : Integrable fun x => φ x * ((M₁ x - M₂ x) * (F x (μ₁ t) - F x (μ₂ t))) :=
    integrable_of_vanish (hφ.continuous.mul ((hM₁.continuous.sub hM₂.continuous).mul
      (cF₁.sub cF₂))) hφc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have iM₁ : Integrable M₁ := integrable_density h₁ htc
  have iM₂ : Integrable M₂ := integrable_density h₂ htc
  -- step 1: the left side is `∫ (A + L₁ - L₂)`
  have hfp₁ : ∫ x, ψ x * deriv (m₁ x) t = ∫ x, L₁ x := by
    rw [← hD₁]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change ψ x * deriv (m₁ x) t = _
      rw [hFP₁ t ht x])
  have hfp₂ : ∫ x, ψ x * deriv (m₂ x) t = ∫ x, L₂ x := by
    rw [← hD₂]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change ψ x * deriv (m₂ x) t = _
      rw [hFP₂ t ht x])
  have step1 : ∫ x, φ x * ((deriv (u₁ x) t - deriv (u₂ x) t) * (m₁ x t - m₂ x t) +
        (u₁ x t - u₂ x t) * (deriv (m₁ x) t - deriv (m₂ x) t)) =
      ∫ x, (A x + L₁ x - L₂ x) := by
    have e : (fun x => φ x * ((deriv (u₁ x) t - deriv (u₂ x) t) * (m₁ x t - m₂ x t) +
        (u₁ x t - u₂ x t) * (deriv (m₁ x) t - deriv (m₂ x) t))) =
        fun x => A x + (ψ x * deriv (m₁ x) t - ψ x * deriv (m₂ x) t) := by
      funext x
      simp only [hA_def, hψ_def, hU₁_def, hU₂_def, hM₁_def, hM₂_def]
      ring
    have iL₁ : Integrable L₁ := iL hU₁ hM₁.continuous
    have iL₂ : Integrable L₂ := iL hU₂ hM₂.continuous
    rw [e, integral_add (f := A) (g := fun x => ψ x * deriv (m₁ x) t - ψ x * deriv (m₂ x) t) iA
      ((iψ cm₁).sub (iψ cm₂)), integral_sub (iψ cm₁) (iψ cm₂), hfp₁, hfp₂,
      integral_sub (f := fun x => A x + L₁ x) (g := L₂) (iA.add iL₁) iL₂,
      integral_add (f := A) (g := L₁) iA iL₁]
    ring
  -- step 2: the pointwise bound
  have hd : ∀ {U : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 U → ∀ y, DifferentiableAt ℝ U y :=
    fun hU y => hU.differentiable (by norm_num) y
  have hd' : ∀ {U : (Fin d → ℝ) → ℝ}, ContDiff ℝ 2 U → ∀ i y,
      DifferentiableAt ℝ (fun z => pderiv i U z) y :=
    fun hU i y => (contDiff_pderiv (k := 1) hU i).differentiable (by norm_num) y
  have hpt : ∀ x, A x + L₁ x - L₂ x ≤
      -(φ x * ((M₁ x - M₂ x) * (F x (μ₁ t) - F x (μ₂ t)))) + d * K₁ * (M₁ x + M₂ x) := by
    intro x
    have hψ1 : ∀ i, pderiv i ψ x = pderiv i φ x * (U₁ x - U₂ x) +
        φ x * (pderiv i U₁ x - pderiv i U₂ x) := fun i => by
      rw [hψ_def, pderiv_mul (hd hφ x) (hd hū x), pderiv_sub (hd hU₁ x) (hd hU₂ x)]
    have hψ2 : ∀ i, pderiv i (fun y => pderiv i ψ y) x =
        pderiv i (fun y => pderiv i φ y) x * (U₁ x - U₂ x) +
          2 * (pderiv i φ x * (pderiv i U₁ x - pderiv i U₂ x)) +
          φ x * (pderiv i (fun y => pderiv i U₁ y) x - pderiv i (fun y => pderiv i U₂ y) x) :=
      fun i => by
        have h := pderiv_pderiv_mul hφ hū i x
        have e : (fun y => pderiv i (fun z => U₁ z - U₂ z) y) =
            fun y => pderiv i U₁ y - pderiv i U₂ y :=
          funext fun y => pderiv_sub (hd hU₁ y) (hd hU₂ y) i
        rw [hψ_def, h, e, pderiv_sub (hd hU₁ x) (hd hU₂ x),
          pderiv_sub (hd' hU₁ i x) (hd' hU₂ i x)]
    have hj₁ := hHJB₁ t ht x
    have hj₂ := hHJB₂ t ht x
    rw [← hU₁_def] at hj₁
    rw [← hU₂_def] at hj₂
    simp only [divergence, grad] at hj₁ hj₂
    have hX : (∑ i, (pderiv i (fun y => pderiv i U₂ y) x - pderiv i (fun y => pderiv i U₁ y) x +
        (pderiv i U₁ x ^ 2 - pderiv i U₂ x ^ 2) / 2)) =
        (∑ i, pderiv i (fun y => pderiv i U₂ y) x) - (∑ i, pderiv i (fun y => pderiv i U₁ y) x) +
          ((∑ i, pderiv i U₁ x ^ 2) - ∑ i, pderiv i U₂ x ^ 2) / 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib]
    have hT : A x + L₁ x - L₂ x + φ x * ((M₁ x - M₂ x) * (F x (μ₁ t) - F x (μ₂ t))) =
        ∑ i, (φ x * (M₁ x - M₂ x) * (pderiv i (fun y => pderiv i U₂ y) x -
          pderiv i (fun y => pderiv i U₁ y) x + (pderiv i U₁ x ^ 2 - pderiv i U₂ x ^ 2) / 2) +
          pderiv i (fun y => pderiv i ψ y) x * (M₁ x - M₂ x) +
          -pderiv i U₁ x * pderiv i ψ x * M₁ x - -pderiv i U₂ x * pderiv i ψ x * M₂ x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hX]
      simp only [hA_def, hL₁_def, hL₂_def, divergence, grad, one_mul, Pi.neg_apply]
      have hd₁ : deriv (u₁ x) t = -(∑ i, pderiv i (fun y => pderiv i U₁ y) x) +
          (∑ i, pderiv i U₁ x ^ 2) / 2 - F x (μ₁ t) := by linarith
      have hd₂ : deriv (u₂ x) t = -(∑ i, pderiv i (fun y => pderiv i U₂ y) x) +
          (∑ i, pderiv i U₂ x ^ 2) / 2 - F x (μ₂ t) := by linarith
      rw [hd₁, hd₂]
      ring
    have hZ : ∀ i, φ x * (M₁ x - M₂ x) * (pderiv i (fun y => pderiv i U₂ y) x -
          pderiv i (fun y => pderiv i U₁ y) x + (pderiv i U₁ x ^ 2 - pderiv i U₂ x ^ 2) / 2) +
          pderiv i (fun y => pderiv i ψ y) x * (M₁ x - M₂ x) +
          -pderiv i U₁ x * pderiv i ψ x * M₁ x - -pderiv i U₂ x * pderiv i ψ x * M₂ x ≤
        K₁ * (M₁ x + M₂ x) := fun i => by
      have hM₁0 : 0 ≤ M₁ x := density_nonneg h₁ htc x
      have hM₂0 : 0 ≤ M₂ x := density_nonneg h₂ htc x
      have hp₁ : |pderiv i U₁ x| ≤ B := (norm_le_pi_norm (grad U₁ x) i).trans ((hB₁ x).2 t ht)
      have hp₂ : |pderiv i U₂ x| ≤ B := (norm_le_pi_norm (grad U₂ x) i).trans ((hB₂ x).2 t ht)
      have hub : |U₁ x - U₂ x| ≤ 2 * B := by
        have := (hB₁ x).1 t htc
        have := (hB₂ x).1 t htc
        rw [abs_le] at *
        constructor <;> linarith
      have hdp : |pderiv i U₁ x - pderiv i U₂ x| ≤ 2 * B := by
        rw [abs_le] at *
        constructor <;> linarith
      have herr := error_term_le (ha' i x) (ha i x) hub hdp hp₁ hp₂ hM₁0 hM₂0
      have hsq : 0 ≤ φ x * ((M₁ x + M₂ x) / 2 * (pderiv i U₁ x - pderiv i U₂ x) ^ 2) :=
        mul_nonneg (hφ0 x) (mul_nonneg (by linarith) (sq_nonneg _))
      -- the Lasry–Lions identity in the coordinate `i`
      have hLL := MathlibExt.GameTheory.MeanFieldEquilibrium.lasryLions_identity (V := ℝ) (M₁ x)
        (M₂ x) (pderiv i U₁ x) (pderiv i U₂ x)
      simp only [Real.norm_eq_abs, sq_abs, Real.inner_apply, smul_eq_mul] at hLL
      rw [hψ1 i, hψ2 i]
      calc _ = ((pderiv i (fun y => pderiv i φ y) x * (U₁ x - U₂ x) +
              2 * pderiv i φ x * (pderiv i U₁ x - pderiv i U₂ x)) * (M₁ x - M₂ x) -
            pderiv i φ x * (U₁ x - U₂ x) * (pderiv i U₁ x * M₁ x - pderiv i U₂ x * M₂ x)) +
          φ x * ((M₁ x - M₂ x) / 2 * (pderiv i U₁ x ^ 2 - pderiv i U₂ x ^ 2) -
            (pderiv i U₁ x - pderiv i U₂ x) * (M₁ x * pderiv i U₁ x - M₂ x * pderiv i U₂ x)) := by
            ring
        _ = ((pderiv i (fun y => pderiv i φ y) x * (U₁ x - U₂ x) +
              2 * pderiv i φ x * (pderiv i U₁ x - pderiv i U₂ x)) * (M₁ x - M₂ x) -
            pderiv i φ x * (U₁ x - U₂ x) * (pderiv i U₁ x * M₁ x - pderiv i U₂ x * M₂ x)) +
          φ x * (-((M₁ x + M₂ x) / 2) * (pderiv i U₁ x - pderiv i U₂ x) ^ 2) := by rw [hLL]
        _ ≤ K₁ * (M₁ x + M₂ x) := by nlinarith [herr, hsq]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hZ i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith [hT]
  -- step 3: integrate
  rw [step1]
  have iL₁ : Integrable L₁ := iL hU₁ hM₁.continuous
  have iL₂ : Integrable L₂ := iL hU₂ hM₂.continuous
  calc ∫ x, (A x + L₁ x - L₂ x)
      ≤ ∫ x, (-(φ x * ((M₁ x - M₂ x) * (F x (μ₁ t) - F x (μ₂ t)))) +
          d * K₁ * (M₁ x + M₂ x)) :=
        integral_mono ((iA.add iL₁).sub iL₂) (iR.neg.add ((iM₁.add iM₂).const_mul _)) hpt
    _ = -(∫ x, φ x * ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))) + 2 * (d * K₁) := by
        rw [integral_add (f := fun x => -(φ x * ((M₁ x - M₂ x) * (F x (μ₁ t) - F x (μ₂ t)))))
          (g := fun x => d * K₁ * (M₁ x + M₂ x)) iR.neg ((iM₁.add iM₂).const_mul _),
          integral_neg, integral_const_mul, integral_add (f := M₁) (g := M₂) iM₁ iM₂,
          integral_density h₁ htc, integral_density h₂ htc]
        ring

private theorem swap_continuousOn {w : (Fin d → ℝ) → ℝ → ℝ} {S : Set ℝ}
    (hw : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => w q.1 q.2) (univ ×ˢ S)) :
    ContinuousOn (fun p : ℝ × (Fin d → ℝ) => w p.2 p.1) (S ×ˢ univ) :=
  hw.comp continuous_swap.continuousOn fun _ hp => ⟨mem_univ _, hp.1⟩

/-- The pairing `Φ(t) = ∫ φ (u₁ - u₂)(m₁ - m₂)` is continuous on `[0, T]`. -/
private theorem continuousOn_pairing (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    ContinuousOn (fun s => ∫ x, φ x * ((u₁ x s - u₂ x s) * (m₁ x s - m₂ x s))) (Icc 0 T) := by
  obtain ⟨hu₁c, hm₁c, -⟩ := id h₁
  obtain ⟨hu₂c, hm₂c, -⟩ := id h₂
  refine continuousOn_integral_of_compact_support hφc ?_ fun s x _ hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  exact (hφ.comp continuous_snd).continuousOn.mul
    (((swap_continuousOn hu₁c).sub (swap_continuousOn hu₂c)).mul
      ((swap_continuousOn hm₁c).sub (swap_continuousOn hm₂c)))

/-- The coupling term `D(t) = ∫ φ (m₁ - m₂)(F(·, μ₁ t) - F(·, μ₂ t))` is continuous on
`(0, T)`. -/
private theorem continuousOn_coupling_pairing (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    ContinuousOn (fun s => ∫ x, φ x * ((m₁ x s - m₂ x s) * (F x (μ₁ s) - F x (μ₂ s))))
      (Ioo 0 T) := by
  obtain ⟨-, hm₁c, -⟩ := id h₁
  obtain ⟨-, hm₂c, -⟩ := id h₂
  have S : (univ : Set (Fin d → ℝ)) ×ˢ Ioo 0 T ⊆ univ ×ˢ Icc 0 T :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  refine continuousOn_integral_of_compact_support hφc ?_ fun s x _ hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  exact (hφ.comp continuous_snd).continuousOn.mul
    (((swap_continuousOn (hm₁c.mono S)).sub (swap_continuousOn (hm₂c.mono S))).mul
      ((swap_continuousOn (w := fun x t => F x (μ₁ t)) (continuousOn_coupling h₁)).sub
        (swap_continuousOn (w := fun x t => F x (μ₂ t)) (continuousOn_coupling h₂))))

private theorem abs_coupling_pairing_le (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) {C₀ : ℝ}
    (hFb : ∀ x (ν : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (ν : Measure (Fin d → ℝ)) → |F x ν| ≤ C₀)
    {φ : (Fin d → ℝ) → ℝ} (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |∫ x, φ x * ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))| ≤ 4 * C₀ := by
  have iM₁ := integrable_density h₁ ht
  have iM₂ := integrable_density h₂ ht
  have hb : ∀ x, ‖φ x * ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))‖ ≤
      2 * C₀ * (m₁ x t + m₂ x t) := fun x => by
    have hF₁ := hFb x (μ₁ t) (moment h₁ ht)
    have hF₂ := hFb x (μ₂ t) (moment h₂ ht)
    have hm₁ := density_nonneg h₁ ht x
    have hm₂ := density_nonneg h₂ ht x
    have hFF : |F x (μ₁ t) - F x (μ₂ t)| ≤ 2 * C₀ := by
      rw [abs_le] at *
      constructor <;> linarith
    have hmm : |m₁ x t - m₂ x t| ≤ m₁ x t + m₂ x t := by
      rw [abs_le]
      constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hφ01 x).1]
    calc φ x * (|m₁ x t - m₂ x t| * |F x (μ₁ t) - F x (μ₂ t)|)
        ≤ 1 * ((m₁ x t + m₂ x t) * (2 * C₀)) :=
          mul_le_mul (hφ01 x).2 (mul_le_mul hmm hFF (abs_nonneg _) (by linarith))
            (by positivity) zero_le_one
      _ = 2 * C₀ * (m₁ x t + m₂ x t) := by ring
  have ig : Integrable fun x => 2 * C₀ * (m₁ x t + m₂ x t) := (iM₁.add iM₂).const_mul _
  have hig : ∫ x, 2 * C₀ * (m₁ x t + m₂ x t) = 4 * C₀ := by
    rw [integral_const_mul, integral_add (f := fun x => m₁ x t) (g := fun x => m₂ x t) iM₁ iM₂,
      integral_density h₁ ht, integral_density h₂ ht]
    ring
  have := norm_integral_le_of_norm_le ig (Eventually.of_forall hb)
  rw [hig] at this
  rwa [← Real.norm_eq_abs]

/-- The pairing `Φ(t) = ∫ φ (u₁ - u₂)(m₁ - m₂)` is differentiable on `(0, T)`, with the
derivative computed under the integral. -/
private theorem hasDerivAt_pairing (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, φ x * ((u₁ x s - u₂ x s) * (m₁ x s - m₂ x s)))
      (∫ x, φ x * ((deriv (u₁ x) t - deriv (u₂ x) t) * (m₁ x t - m₂ x t) +
        (u₁ x t - u₂ x t) * (deriv (m₁ x) t - deriv (m₂ x) t))) t := by
  obtain ⟨hu₁c, hm₁c, -, hC1₁, ⟨hu₁t, -, -⟩, ⟨hm₁t, -, -⟩, -⟩ := id h₁
  obtain ⟨hu₂c, hm₂c, -, hC1₂, ⟨hu₂t, -, -⟩, ⟨hm₂t, -, -⟩, -⟩ := id h₂
  have S : (univ : Set (Fin d → ℝ)) ×ˢ Ioo 0 T ⊆ univ ×ˢ Icc 0 T :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  have hab : Icc (t / 2) ((t + T) / 2) ⊆ Ioo 0 T := fun s hs =>
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have htab : t ∈ Ioo (t / 2) ((t + T) / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg' : ContinuousOn (fun q : (Fin d → ℝ) × ℝ =>
      (deriv (u₁ q.1) q.2 - deriv (u₂ q.1) q.2) * (m₁ q.1 q.2 - m₂ q.1 q.2) +
        (u₁ q.1 q.2 - u₂ q.1 q.2) * (deriv (m₁ q.1) q.2 - deriv (m₂ q.1) q.2))
      (univ ×ˢ Ioo 0 T) :=
    ((hu₁t.sub hu₂t).mul ((hm₁c.mono S).sub (hm₂c.mono S))).add
      (((hu₁c.mono S).sub (hu₂c.mono S)).mul (hm₁t.sub hm₂t))
  obtain ⟨C, hC⟩ :=
    (hφc.prod (isCompact_Icc (a := t / 2) (b := (t + T) / 2))).exists_bound_of_continuousOn
      (hg'.mono (prod_mono (subset_univ _) hab))
  have hdiff : ∀ {w : (Fin d → ℝ) → ℝ → ℝ}, (∀ x, ContDiffOn ℝ 1 (w x) (Ioo 0 T)) →
      ∀ x, ∀ s ∈ Ioo 0 T, HasDerivAt (w x) (deriv (w x) s) s := fun hw x s hs =>
    (((hw x).differentiableOn one_ne_zero) s hs).differentiableAt
      (Ioo_mem_nhds hs.1 hs.2) |>.hasDerivAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => |φ x| * C)
    (F := fun s x => φ x * ((u₁ x s - u₂ x s) * (m₁ x s - m₂ x s)))
    (F' := fun s x => φ x * ((deriv (u₁ x) s - deriv (u₂ x) s) * (m₁ x s - m₂ x s) +
      (u₁ x s - u₂ x s) * (deriv (m₁ x) s - deriv (m₂ x) s)))
    (Ioo_mem_nhds htab.1 htab.2) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    exact (hφ.mul (((continuous_slice hu₁c hs').sub (continuous_slice hu₂c hs')).mul
      ((continuous_slice hm₁c hs').sub (continuous_slice hm₂c hs')))).aestronglyMeasurable
  · have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    exact integrable_of_vanish (hφ.mul (((continuous_slice hu₁c ht').sub
      (continuous_slice hu₂c ht')).mul ((continuous_slice hm₁c ht').sub
        (continuous_slice hm₂c ht')))) hφc fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx]
  · exact (hφ.mul (continuous_slice (w := fun x t =>
      (deriv (u₁ x) t - deriv (u₂ x) t) * (m₁ x t - m₂ x t) +
        (u₁ x t - u₂ x t) * (deriv (m₁ x) t - deriv (m₂ x) t)) hg' ht)).aestronglyMeasurable
  · refine Eventually.of_forall fun x s hs => ?_
    by_cases hx : x ∈ tsupport φ
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (by
        simpa [Real.norm_eq_abs] using hC (x, s) ⟨hx, Ioo_subset_Icc_self hs⟩) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · exact (hφ.abs.mul continuous_const).integrable_of_hasCompactSupport
      ((hφc.comp_left (g := fun r : ℝ => |r|) abs_zero).mul_right)
  · refine Eventually.of_forall fun x s hs => ?_
    have hs' : s ∈ Ioo 0 T := hab (Ioo_subset_Icc_self hs)
    exact (((hdiff (fun x => (hC1₁ x).1) x s hs').sub (hdiff (fun x => (hC1₂ x).1) x s hs')).mul
      ((hdiff (fun x => (hC1₁ x).2) x s hs').sub
        (hdiff (fun x => (hC1₂ x).2) x s hs'))).const_mul (φ x)

/-- **One cutoff.** `Φ(T) ≤ -∫₀ᵀ D + T · 2 d K` with `Φ(0) = 0`, where `K = O(a + a')`. -/
private theorem pairing_le (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) (hT : 0 < T) {B : ℝ}
    (hB₁ : ∀ x, (∀ t ∈ Icc 0 T, |u₁ x t| ≤ B) ∧ ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₁ y t) x‖ ≤ B)
    (hB₂ : ∀ x, (∀ t ∈ Icc 0 T, |u₂ x t| ≤ B) ∧ ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₂ y t) x‖ ≤ B)
    {C₀ : ℝ} (hFb : ∀ x (ν : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (ν : Measure (Fin d → ℝ)) → |F x ν| ≤ C₀)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {a a' : ℝ} (ha : ∀ i x, |pderiv i φ x| ≤ a)
    (ha' : ∀ i x, |pderiv i (fun y => pderiv i φ y) x| ≤ a') :
    ∫ x, φ x * ((u₁ x T - u₂ x T) * (m₁ x T - m₂ x T)) ≤
      -(∫ t in 0..T, ∫ x, φ x * ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))) +
        T * (2 * (d * (2 * B * a' + 4 * B * a + 2 * B ^ 2 * a))) := by
  set D : ℝ → ℝ := fun t => ∫ x, φ x * ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))
    with hD
  set c : ℝ := 2 * (d * (2 * B * a' + 4 * B * a + 2 * B ^ 2 * a)) with hc
  have hDint : IntegrableOn D (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    refine ⟨(continuousOn_coupling_pairing h₁ h₂ hφ.continuous hφc).aestronglyMeasurable
      measurableSet_Ioo, HasFiniteIntegral.restrict_of_bounded (C := 4 * C₀)
        measure_Ioo_lt_top ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact abs_coupling_pairing_le h₁ h₂ hFb hφ01 (Ioo_subset_Icc_self ht)
  have hgint : IntegrableOn (fun t => -D t + c) (Icc 0 T) :=
    hDint.neg.add (integrableOn_const measure_Icc_lt_top.ne)
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT.le
    (continuousOn_pairing h₁ h₂ hφ.continuous hφc)
    (fun t ht => (hasDerivAt_pairing h₁ h₂ hφ.continuous hφc ht).hasDerivWithinAt) hgint
    (fun t ht => duality_le h₁ h₂ hB₁ hB₂ hφ hφc (fun x => (hφ01 x).1) ha ha' ht)
  have h0 : ∫ x, φ x * ((u₁ x 0 - u₂ x 0) * (m₁ x 0 - m₂ x 0)) = 0 := by
    have e : ∀ x, m₁ x 0 = m₂ x 0 := fun x =>
      (h₁.2.2.2.2.2.2.2.2.2.1 x).trans (h₂.2.2.2.2.2.2.2.2.2.1 x).symm
    simp [e]
  have hDi : IntervalIntegrable D volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hDint
  rw [h0, sub_zero, intervalIntegral.integral_add (f := fun t => -D t) (g := fun _ => c)
    hDi.neg intervalIntegrable_const,
    intervalIntegral.integral_neg, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at key
  exact key

private theorem density_eq_of_measure_eq (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hμ : μ₁ t = μ₂ t) (x : Fin d → ℝ) : m₁ x t = m₂ x t := by
  obtain ⟨-, hm₁c, -, -, -, -, hdens₁, -⟩ := id h₁
  obtain ⟨-, hm₂c, -, -, -, -, hdens₂, -⟩ := id h₂
  have c₁ : Continuous fun x => ENNReal.ofReal (m₁ x t) :=
    ENNReal.continuous_ofReal.comp (continuous_slice hm₁c ht)
  have c₂ : Continuous fun x => ENNReal.ofReal (m₂ x t) :=
    ENNReal.continuous_ofReal.comp (continuous_slice hm₂c ht)
  have e : volume.withDensity (fun x => ENNReal.ofReal (m₁ x t)) =
      volume.withDensity (fun x => ENNReal.ofReal (m₂ x t)) := by
    rw [← (hdens₁ t ht).2.1, ← (hdens₂ t ht).2.1, hμ]
  rw [withDensity_eq_iff_of_sigmaFinite c₁.aemeasurable c₂.aemeasurable,
    c₁.ae_eq_iff_eq volume c₂] at e
  exact (ENNReal.ofReal_eq_ofReal_iff ((hdens₁ t ht).1 x) ((hdens₂ t ht).1 x)).1 (congrFun e x)

/-- **Uniqueness for the Hamilton–Jacobi–Bellman equation.** With the same measures `μ t`, the
difference `u₁ - u₂` of two bounded solutions with bounded gradients is `≤ 0`. -/
private theorem value_sub_nonpos (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂) (hT : 0 < T) {B : ℝ}
    (hB₁ : ∀ x, (∀ t ∈ Icc 0 T, |u₁ x t| ≤ B) ∧ ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₁ y t) x‖ ≤ B)
    (hB₂ : ∀ x, (∀ t ∈ Icc 0 T, |u₂ x t| ≤ B) ∧ ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₂ y t) x‖ ≤ B)
    (hμ : ∀ t ∈ Icc 0 T, μ₁ t = μ₂ t) : ∀ x, ∀ t ∈ Icc 0 T, u₁ x t - u₂ x t ≤ 0 := by
  obtain ⟨hu₁c, -, hC2₁, hC1₁, -, -, -, hHJB₁, -, -, hterm₁⟩ := id h₁
  obtain ⟨hu₂c, -, hC2₂, hC1₂, -, -, -, hHJB₂, -, -, hterm₂⟩ := id h₂
  have hdt : ∀ {w : (Fin d → ℝ) → ℝ → ℝ}, (∀ x, ContDiffOn ℝ 1 (w x) (Ioo 0 T)) →
      ∀ x, ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ (w x) s := fun hw x s hs =>
    (((hw x).differentiableOn one_ne_zero) s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)
  have hvc : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => u₁ q.1 q.2 - u₂ q.1 q.2)
      (univ ×ˢ Icc 0 T) := hu₁c.sub hu₂c
  have hTv : ∀ x, u₁ x T - u₂ x T ≤ 0 := fun x => by
    rw [hterm₁ x, hterm₂ x, hμ T ⟨hT.le, le_rfl⟩, sub_self]
  -- on `[t₀, T]` for every `0 < t₀ < T`
  have hmain : ∀ t₀ ∈ Ioo 0 T, ∀ x, ∀ t ∈ Icc t₀ T, u₁ x t - u₂ x t ≤ 0 := by
    intro t₀ ht₀
    have hsub : Ico t₀ T ⊆ Ioo 0 T := fun s hs => ⟨ht₀.1.trans_le hs.1, hs.2⟩
    refine le_zero_of_backwardKolmogorov (M := 2 * B) (B := B)
      (b := fun x t i => (pderiv i (fun y => u₁ y t) x + pderiv i (fun y => u₂ y t) x) / 2)
      (hvc.mono (prod_mono subset_rfl (Icc_subset_Icc_left ht₀.1.le)))
      (fun x t ht => ?_) (fun t ht => ((hC2₁ t (hsub ht)).1.sub (hC2₂ t (hsub ht)).1))
      (fun x t ht => (hdt (fun x => (hC1₁ x).1) x t (hsub ht)).sub
        (hdt (fun x => (hC1₂ x).1) x t (hsub ht))) (fun x t ht i => ?_) (fun x t ht => ?_) hTv
    · have htc : t ∈ Icc 0 T := ⟨ht₀.1.le.trans ht.1, ht.2⟩
      have h1 := abs_le.1 ((hB₁ x).1 t htc)
      have h2 := abs_le.1 ((hB₂ x).1 t htc)
      linarith [h1.2, h2.1]
    · have hts := hsub ht
      have hp₁ : |pderiv i (fun y => u₁ y t) x| ≤ B :=
        (norm_le_pi_norm (grad (fun y => u₁ y t) x) i).trans ((hB₁ x).2 t hts)
      have hp₂ : |pderiv i (fun y => u₂ y t) x| ≤ B :=
        (norm_le_pi_norm (grad (fun y => u₂ y t) x) i).trans ((hB₂ x).2 t hts)
      rw [abs_div, abs_two, div_le_iff₀ two_pos]
      linarith [abs_add_le (pderiv i (fun y => u₁ y t) x) (pderiv i (fun y => u₂ y t) x)]
    · have hts := hsub ht
      have hU₁ := (hC2₁ t hts).1
      have hU₂ := (hC2₂ t hts).1
      have hd₁ := hU₁.differentiable (by norm_num)
      have hd₂ := hU₂.differentiable (by norm_num)
      have hd₁' : ∀ i, Differentiable ℝ fun y => pderiv i (fun z => u₁ z t) y := fun i =>
        (contDiff_pderiv (k := 1) hU₁ i).differentiable (by norm_num)
      have hd₂' : ∀ i, Differentiable ℝ fun y => pderiv i (fun z => u₂ z t) y := fun i =>
        (contDiff_pderiv (k := 1) hU₂ i).differentiable (by norm_num)
      have hj₁ := hHJB₁ t hts x
      have hj₂ := hHJB₂ t hts x
      rw [hμ t (Ioo_subset_Icc_self hts)] at hj₁
      simp only [divergence, grad] at hj₁ hj₂ ⊢
      have e1 : deriv (fun s => u₁ x s - u₂ x s) t = deriv (u₁ x) t - deriv (u₂ x) t :=
        deriv_sub (hdt (fun x => (hC1₁ x).1) x t hts) (hdt (fun x => (hC1₂ x).1) x t hts)
      have e2 : ∀ i, pderiv i (fun y => u₁ y t - u₂ y t) x =
          pderiv i (fun y => u₁ y t) x - pderiv i (fun y => u₂ y t) x := fun i =>
        pderiv_sub (hd₁ x) (hd₂ x) i
      have e3 : ∀ i, pderiv i (fun y => pderiv i (fun y => u₁ y t - u₂ y t) y) x =
          pderiv i (fun y => pderiv i (fun y => u₁ y t) y) x -
            pderiv i (fun y => pderiv i (fun y => u₂ y t) y) x := fun i => by
        have e : (fun y => pderiv i (fun y => u₁ y t - u₂ y t) y) =
            fun y => pderiv i (fun y => u₁ y t) y - pderiv i (fun y => u₂ y t) y :=
          funext fun y => pderiv_sub (hd₁ y) (hd₂ y) i
        rw [e, pderiv_sub (hd₁' i x) (hd₂' i x)]
      simp only [e1, e2, e3, Finset.sum_sub_distrib]
      have hsq : ∑ i, (pderiv i (fun y => u₁ y t) x + pderiv i (fun y => u₂ y t) x) / 2 *
          (pderiv i (fun y => u₁ y t) x - pderiv i (fun y => u₂ y t) x) =
          ((∑ i, pderiv i (fun y => u₁ y t) x ^ 2) -
            ∑ i, pderiv i (fun y => u₂ y t) x ^ 2) / 2 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsq]
      linarith
  intro x t ht
  rcases eq_or_lt_of_le ht.2 with hTt | htT
  · rw [hTt]
    exact hTv x
  rcases eq_or_lt_of_le ht.1 with h0t | h0t
  · -- `t = 0`: a limit from `(0, T)`
    have hcl : t ∈ closure (Ioo 0 T) := by
      rw [closure_Ioo hT.ne]
      exact ht
    refine le_on_closure (f := fun s => u₁ x s - u₂ x s) (g := fun _ => (0 : ℝ))
      (fun s hs => hmain s hs x s ⟨le_rfl, hs.2.le⟩) ?_ continuousOn_const hcl
    rw [closure_Ioo hT.ne]
    exact continuousOn_time_slice (w := fun x s => u₁ x s - u₂ x s) hvc x
  · exact hmain t ⟨h0t, htT⟩ x t ⟨le_rfl, ht.2⟩

end TwoSolutions

/-- **Uniqueness for the mean field game system with bounded `u` and `Du` under monotonicity.**
(J.-M. Lasry and P.-L. Lions, *Jeux à champ moyen. II – Horizon fini et contrôle optimal*,
C. R. Acad. Sci. Paris, Sér. I 343 (2006) 679–684, §3, Théorème 3.1 (p. 682); P. Cardaliaguet,
*Notes on Mean Field Games*, version of 27 September 2013, Theorem 3.6, uniqueness part.)
Let `T > 0` and let `C₀` be such that, with `P₁` the probability measures `ν` on `ℝᵈ` with
`∫ ‖y‖ dν(y) < ∞`:
1. `|F(x, ν)| ≤ C₀` and `|G(x, ν)| ≤ C₀` for all `x ∈ ℝᵈ` and `ν ∈ P₁`;
2. `|F(x₁, ν₁) - F(x₂, ν₂)| ≤ C₀ (‖x₁ - x₂‖ + W₁(ν₁, ν₂))` for all `x₁, x₂` and `ν₁, ν₂ ∈ P₁`,
   and likewise for `G`;
3. `m₀ ≥ 0`, `∫ m₀ = 1`, `|m₀(x) - m₀(y)| ≤ C ‖x - y‖^α` for some `α ∈ (0, 1]` and `C`, and
   `∫ ‖x‖² m₀(x) dx < ∞`;
4. (17) `∫ (F(x, ν₁) - F(x, ν₂)) d(ν₁ - ν₂)(x) > 0` for `ν₁ ≠ ν₂` in `P₁`, and
   (18) `∫ (G(x, ν₁) - G(x, ν₂)) d(ν₁ - ν₂)(x) ≥ 0` for `ν₁, ν₂ ∈ P₁`.

If `(u₁, m₁)` and `(u₂, m₂)` are classical solutions of the mean field game system with data
`F, G, m₀` on `[0, T]` (`IsMFGClassicalSolution`, with measures `μ₁(t)`, `μ₂(t)`), and for each
`k = 1, 2` there is `B` with `|u_k(x, t)| ≤ B` for `0 ≤ t ≤ T` and `‖Du_k(x, t)‖ ≤ B` for
`0 < t < T`, then `u₁(x, t) = u₂(x, t)` and `m₁(x, t) = m₂(x, t)` for all `x` and `0 ≤ t ≤ T`.
Norms on `ℝᵈ` are the sup norm `‖x‖ = maxᵢ |xᵢ|`.

Lasry and Lions's Théorème 3.1: let all functions be defined on `Q = [0, 1]ᵈ` and periodic in
each coordinate, with time running backward relative to the statement here (their conditions are
`v(·, 0) = v₀[m(0)]` and `m(·, T) = m₀`); let `ν > 0`, let `m₀ > 0` be smooth with
`∫_Q m₀ = 1`, let the Hamiltonian `H(x, p)` be convex and `C¹` in `p` and Lipschitz in `x`
uniformly for bounded `p`, and let the couplings `V` and `v₀` satisfy their condition (9):
`∫_Q (A[m₁] - A[m₂])(m₁ - m₂) dx ≤ 0` implies `A[m₁] = A[m₂]`, for `A = V` and `A = v₀`. Then
smooth solutions of their system (1)–(2) are unique. Compared with it, the statement here
* is set on `ℝᵈ` instead of the torus, another domain (their note remarks, p. 680, that its
  results extend to `ℝᵈ` "avec des conditions convenables à l'infini");
* takes `H(x, p) = |p|²/2` and `ν = 1` (a special case), with `V[m] = F(·, m)` and
  `v₀[m] = G(·, m)`;
* assumes (17), which implies (9) for `F` (a stronger hypothesis), and (18), which (9) for `G`
  implies (a weaker hypothesis), and assumes conditions 1–2 on `F` and `G` (added hypotheses);
* asks of `m₀` Hölder continuity and `m₀ ≥ 0` instead of smoothness and `m₀ > 0` (a weaker
  hypothesis), and, on `ℝᵈ`, a finite second moment;
* takes classical solutions, `C²` in space and `C¹` in time for `0 < t < T`, instead of smooth
  ones (a weaker requirement), with bounded `u` and `Du` (an added hypothesis).

Cardaliaguet's Theorem 3.6: under assumptions 1–3 and conditions (17)–(18), the mean field game
system (8) has a unique classical solution. The bounds on `u_k` and `Du_k` are a hypothesis that
his statement does not make.

Source: J.-M. Lasry and P.-L. Lions, C. R. Acad. Sci. Paris, Sér. I 343 (2006) 679–684, §3,
Théorème 3.1 (p. 682) and its duality proof (pp. 682–683); and P. Cardaliaguet, *Notes on Mean
Field Games*, version of 27 September 2013, proof of Theorem 3.6 (pp. 14–15), whose argument and
numbering the proof here follows: the duality argument, which opens with the remark that any map
of class `C²` may be used as a test function for `m`, "by regularizing and truncating" it with
cut-off functions `φ_ε(t) ψ_R(x)`. Derived here: the truncation with smooth cutoffs `φ_R`, whose
first and second derivatives are bounded by `C / R` and `C / R²`, so that the bounds on `u` and
`Du` make its error terms `O(1/R)`; and the last step `u₁ = u₂`, from a maximum principle, where
Cardaliaguet says only that `u₁` and `u₂` "solve the same equation" (p. 15). -/
theorem isMFGClassicalSolution_unique
    (F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ) (m₀ : (Fin d → ℝ) → ℝ)
    {T : ℝ} (hT : 0 < T) (C₀ : ℝ)
    (hFb : ∀ x (μ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin d → ℝ)) → |F x μ| ≤ C₀)
    (_hGb : ∀ x (μ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin d → ℝ)) → |G x μ| ≤ C₀)
    (_hFL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) →
      |F x₁ μ₁ - F x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
    (_hGL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ)),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) →
      |G x₁ μ₁ - G x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
    (_hm₀ : (∀ x, 0 ≤ m₀ x) ∧ ∫ x, m₀ x = 1 ∧
      (∃ α ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ x y, |m₀ x - m₀ y| ≤ C * ‖x - y‖ ^ α) ∧
      Integrable (fun x => ‖x‖ ^ 2 * m₀ x))
    (hFmono : ∀ μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) → μ₁ ≠ μ₂ →
      0 < (∫ x, (F x μ₁ - F x μ₂) ∂(μ₁ : Measure (Fin d → ℝ))) -
        ∫ x, (F x μ₁ - F x μ₂) ∂(μ₂ : Measure (Fin d → ℝ)))
    (hGmono : ∀ μ₁ μ₂ : ProbabilityMeasure (Fin d → ℝ),
      Integrable (fun y => ‖y‖) (μ₁ : Measure (Fin d → ℝ)) →
      Integrable (fun y => ‖y‖) (μ₂ : Measure (Fin d → ℝ)) →
      0 ≤ (∫ x, (G x μ₁ - G x μ₂) ∂(μ₁ : Measure (Fin d → ℝ))) -
        ∫ x, (G x μ₁ - G x μ₂) ∂(μ₂ : Measure (Fin d → ℝ)))
    {u₁ m₁ u₂ m₂ : (Fin d → ℝ) → ℝ → ℝ} {μ₁ μ₂ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h₁ : IsMFGClassicalSolution F G m₀ T u₁ m₁ μ₁)
    (h₂ : IsMFGClassicalSolution F G m₀ T u₂ m₂ μ₂)
    (hbd₁ : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u₁ x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₁ y t) x‖ ≤ B)
    (hbd₂ : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u₂ x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₂ y t) x‖ ≤ B) :
    ∀ x, ∀ t ∈ Icc 0 T, u₁ x t = u₂ x t ∧ m₁ x t = m₂ x t := by
  obtain ⟨B₁, hB₁⟩ := hbd₁
  obtain ⟨B₂, hB₂⟩ := hbd₂
  set B := max B₁ B₂ with hB_def
  have hB₁' : ∀ x, (∀ t ∈ Icc 0 T, |u₁ x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₁ y t) x‖ ≤ B := fun x =>
    ⟨fun t ht => ((hB₁ x).1 t ht).trans (le_max_left _ _),
      fun t ht => ((hB₁ x).2 t ht).trans (le_max_left _ _)⟩
  have hB₂' : ∀ x, (∀ t ∈ Icc 0 T, |u₂ x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u₂ y t) x‖ ≤ B := fun x =>
    ⟨fun t ht => ((hB₂ x).1 t ht).trans (le_max_right _ _),
      fun t ht => ((hB₂ x).2 t ht).trans (le_max_right _ _)⟩
  have hTc : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  -- the cutoffs `φₙ = φ_{n+1}`
  obtain ⟨C, -, hcut⟩ := exists_cutoff d
  choose φ hφ' hφc hφ01 hφ1 hφd using fun n : ℕ => hcut ((n : ℝ) + 1) (by positivity)
  have hφ : ∀ n, ContDiff ℝ 2 (φ n) := fun n => contDiff_infty.1 (hφ' n) 2
  have hφlim : ∀ x, Tendsto (fun n : ℕ => φ n x) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
    refine (hφ1 n x ?_).symm
    have h1 := Nat.le_ceil ‖x‖
    have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- the coupling term and the terminal term
  set D : ℝ → ℝ := fun t => ∫ x, (m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)) with hD
  set L : ℝ := ∫ x, (u₁ x T - u₂ x T) * (m₁ x T - m₂ x T) with hL
  have cF : ∀ {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)} {u m : (Fin d → ℝ) → ℝ → ℝ},
      IsMFGClassicalSolution F G m₀ T u m μ → ∀ t ∈ Ioo 0 T, Continuous fun x => F x (μ t) :=
    fun {μ u m} h t ht => continuous_slice (w := fun x t => F x (μ t)) (continuousOn_coupling h) ht
  have hDform : ∀ t ∈ Ioo 0 T, D t = (∫ x, (F x (μ₁ t) - F x (μ₂ t)) ∂(μ₁ t : Measure _)) -
      ∫ x, (F x (μ₁ t) - F x (μ₂ t)) ∂(μ₂ t : Measure _) := by
    intro t ht
    have htc := Ioo_subset_Icc_self ht
    have hbF : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ‖F x (μ₁ t) - F x (μ₂ t)‖ ≤ 2 * C₀ :=
      Eventually.of_forall fun x => by
        have h1 := abs_le.1 (hFb x (μ₁ t) (moment h₁ htc))
        have h2 := abs_le.1 (hFb x (μ₂ t) (moment h₂ htc))
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    have hm : AEStronglyMeasurable (fun x => F x (μ₁ t) - F x (μ₂ t)) volume :=
      ((cF h₁ t ht).sub (cF h₂ t ht)).aestronglyMeasurable
    rw [integral_eq_integral_mul_density h₁ htc, integral_eq_integral_mul_density h₂ htc,
      ← integral_sub ((integrable_density h₁ htc).bdd_mul hm hbF)
        ((integrable_density h₂ htc).bdd_mul hm hbF)]
    change (∫ x, (m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t))) = _
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hDnonneg : ∀ t ∈ Ioo 0 T, 0 ≤ D t := fun t ht => by
    rw [hDform t ht]
    by_cases hμ : μ₁ t = μ₂ t
    · simp [hμ]
    · exact (hFmono _ _ (moment h₁ (Ioo_subset_Icc_self ht))
        (moment h₂ (Ioo_subset_Icc_self ht)) hμ).le
  have hDlim : ∀ t ∈ Ioo 0 T, Tendsto (fun n : ℕ =>
      ∫ x, φ n x * ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))) atTop (𝓝 (D t)) := by
    intro t ht
    have htc := Ioo_subset_Icc_self ht
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * C₀ * (m₁ x t + m₂ x t)) (fun n => ?_)
      (((integrable_density h₁ htc).add (integrable_density h₂ htc)).const_mul _)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((hφ n).continuous.mul (((continuous_slice h₁.2.1 htc).sub
        (continuous_slice h₂.2.1 htc)).mul ((cF h₁ t ht).sub (cF h₂ t ht)))).aestronglyMeasurable
    · have h1 := abs_le.1 (hFb x (μ₁ t) (moment h₁ htc))
      have h2 := abs_le.1 (hFb x (μ₂ t) (moment h₂ htc))
      have hm₁ := density_nonneg h₁ htc x
      have hm₂ := density_nonneg h₂ htc x
      have hFF : |F x (μ₁ t) - F x (μ₂ t)| ≤ 2 * C₀ := by
        rw [abs_le]
        constructor <;> linarith
      have hmm : |m₁ x t - m₂ x t| ≤ m₁ x t + m₂ x t := by
        rw [abs_le]
        constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hφ01 n x).1]
      calc φ n x * (|m₁ x t - m₂ x t| * |F x (μ₁ t) - F x (μ₂ t)|)
          ≤ 1 * ((m₁ x t + m₂ x t) * (2 * C₀)) :=
            mul_le_mul (hφ01 n x).2 (mul_le_mul hmm hFF (abs_nonneg _) (by linarith))
              (by positivity) zero_le_one
        _ = 2 * C₀ * (m₁ x t + m₂ x t) := by ring
    · simpa using (hφlim x).mul_const ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))
  -- the limit of the inequality of `pairing_le`
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T := by
    rw [ae_iff]
    simp
  have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    rw [ae_iff]
    simp
  have hDmeas : AEStronglyMeasurable D (volume.restrict (Ι 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun (n : ℕ) t =>
      ∫ x, φ n x * ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))) (fun n => ?_) ?_
    · rw [uIoc_of_le hT.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (continuousOn_coupling_pairing h₁ h₂ (hφ n).continuous (hφc n)).aestronglyMeasurable
        measurableSet_Ioo
    · rw [uIoc_of_le hT.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htT
      exact hDlim t ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩
  have hDbd : ∀ t ∈ Icc 0 T, ‖D t‖ ≤ 4 * C₀ := fun t ht => by
    have := abs_coupling_pairing_le h₁ h₂ hFb (φ := fun _ => 1)
      (fun _ => ⟨zero_le_one, le_rfl⟩) ht
    simpa [hD, Real.norm_eq_abs] using this
  have hDi : IntervalIntegrable D volume 0 T := by
    rw [intervalIntegrable_iff, uIoc_of_le hT.le]
    refine ⟨by simpa [uIoc_of_le hT.le] using hDmeas, HasFiniteIntegral.restrict_of_bounded
      (C := 4 * C₀) measure_Ioc_lt_top ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hDbd t (Ioc_subset_Icc_self ht)
  have hlim2 : Tendsto (fun n : ℕ => ∫ t in 0..T,
      ∫ x, φ n x * ((m₁ x t - m₂ x t) * (F x (μ₁ t) - F x (μ₂ t)))) atTop
      (𝓝 (∫ t in 0..T, D t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 4 * C₀)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      intervalIntegrable_const ?_
    · rw [uIoc_of_le hT.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (continuousOn_coupling_pairing h₁ h₂ (hφ n).continuous (hφc n)).aestronglyMeasurable
        measurableSet_Ioo
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hT.le] at ht
      exact abs_coupling_pairing_le h₁ h₂ hFb (hφ01 n) (Ioc_subset_Icc_self ht)
    · filter_upwards [hne] with t htT ht
      rw [uIoc_of_le hT.le] at ht
      exact hDlim t ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩
  have hlim1 : Tendsto (fun n : ℕ => ∫ x, φ n x * ((u₁ x T - u₂ x T) * (m₁ x T - m₂ x T)))
      atTop (𝓝 L) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * B * (m₁ x T + m₂ x T))
      (fun n => ?_) (((integrable_density h₁ hTc).add (integrable_density h₂ hTc)).const_mul _)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((hφ n).continuous.mul (((continuous_slice h₁.1 hTc).sub
        (continuous_slice h₂.1 hTc)).mul ((continuous_slice h₁.2.1 hTc).sub
          (continuous_slice h₂.2.1 hTc)))).aestronglyMeasurable
    · have h1 := abs_le.1 ((hB₁' x).1 T hTc)
      have h2 := abs_le.1 ((hB₂' x).1 T hTc)
      have hm₁ := density_nonneg h₁ hTc x
      have hm₂ := density_nonneg h₂ hTc x
      have huu : |u₁ x T - u₂ x T| ≤ 2 * B := by
        rw [abs_le]
        constructor <;> linarith
      have hmm : |m₁ x T - m₂ x T| ≤ m₁ x T + m₂ x T := by
        rw [abs_le]
        constructor <;> linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hφ01 n x).1]
      calc φ n x * (|u₁ x T - u₂ x T| * |m₁ x T - m₂ x T|)
          ≤ 1 * ((2 * B) * (m₁ x T + m₂ x T)) :=
            mul_le_mul (hφ01 n x).2 (mul_le_mul huu hmm (abs_nonneg _) (by linarith))
              (by positivity) zero_le_one
        _ = 2 * B * (m₁ x T + m₂ x T) := by ring
    · simpa using (hφlim x).mul_const ((u₁ x T - u₂ x T) * (m₁ x T - m₂ x T))
  have hK : Tendsto (fun n : ℕ => T * (2 * (d * (2 * B * (C / ((n : ℝ) + 1) ^ 2) +
      4 * B * (C / ((n : ℝ) + 1)) + 2 * B ^ 2 * (C / ((n : ℝ) + 1)))))) atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hg : Continuous fun y : ℝ =>
        T * (2 * (d * (2 * B * (C * y ^ 2) + 4 * B * (C * y) + 2 * B ^ 2 * (C * y)))) := by
      fun_prop
    have := (hg.tendsto 0).comp he
    simp only [Function.comp_def] at this
    convert this using 2 with n
    · field_simp
    · simp
  have hle : L ≤ -(∫ t in 0..T, D t) := by
    have := le_of_tendsto_of_tendsto' hlim1 (hlim2.neg.add hK) fun n =>
      pairing_le h₁ h₂ hT hB₁' hB₂' hFb (hφ n) (hφc n) (hφ01 n) (fun i x => (hφd n i x).1)
        (fun i x => (hφd n i x).2)
    simpa using this
  -- `L ≥ 0` by (18)
  have hL0 : 0 ≤ L := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hterm₁⟩ := id h₁
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hterm₂⟩ := id h₂
    have hcu : Continuous fun x => G x (μ₁ T) - G x (μ₂ T) := by
      have hc : Continuous fun x => u₁ x T - u₂ x T :=
        (continuous_slice h₁.1 hTc).sub (continuous_slice h₂.1 hTc)
      refine hc.congr fun x => ?_
      rw [hterm₁ x, hterm₂ x]
    have hbG : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ‖G x (μ₁ T) - G x (μ₂ T)‖ ≤ 2 * B :=
      Eventually.of_forall fun x => by
        have h1 := abs_le.1 ((hB₁' x).1 T hTc)
        have h2 := abs_le.1 ((hB₂' x).1 T hTc)
        rw [← hterm₁ x, ← hterm₂ x, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    have e : L = (∫ x, (G x (μ₁ T) - G x (μ₂ T)) ∂(μ₁ T : Measure _)) -
        ∫ x, (G x (μ₁ T) - G x (μ₂ T)) ∂(μ₂ T : Measure _) := by
      rw [integral_eq_integral_mul_density h₁ hTc, integral_eq_integral_mul_density h₂ hTc,
        ← integral_sub ((integrable_density h₁ hTc).bdd_mul hcu.aestronglyMeasurable hbG)
          ((integrable_density h₂ hTc).bdd_mul hcu.aestronglyMeasurable hbG), hL]
      congr 1
      funext x
      rw [hterm₁ x, hterm₂ x]
      ring
    rw [e]
    exact hGmono _ _ (moment h₁ hTc) (moment h₂ hTc)
  -- hence `D = 0` almost everywhere on `(0, T)`, and the measures agree almost everywhere
  have hD0 : ∫ t in 0..T, D t = 0 := by
    refine le_antisymm (by linarith) (intervalIntegral.integral_nonneg_of_ae_restrict hT.le ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne,
      ae_restrict_of_ae hne0] with t ht htT ht0
    exact hDnonneg t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
  have hDae : D =ᵐ[volume.restrict (Ioc 0 T ∪ Ioc T 0)] 0 := by
    refine (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae ?_ hDi).1 hD0
    rw [Ioc_eq_empty (not_lt.2 hT.le), union_empty]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htT
    exact hDnonneg t ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩
  rw [Ioc_eq_empty (not_lt.2 hT.le), union_empty, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hDae
  have hmeq : ∀ x, ∀ t ∈ Icc 0 T, m₁ x t = m₂ x t := by
    intro x
    refine Measure.eqOn_of_ae_eq (μ := (volume : Measure ℝ)) ?_ (continuousOn_time_slice h₁.2.1 x)
      (continuousOn_time_slice h₂.2.1 x) (by rw [interior_Icc, closure_Ioo hT.ne])
    filter_upwards [hDae, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne,
      ae_restrict_of_ae hne0] with t hDt ht htT ht0
    have hto : t ∈ Ioo 0 T := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
    refine density_eq_of_measure_eq h₁ h₂ ht ?_ x
    by_contra hμ
    have := hFmono _ _ (moment h₁ ht) (moment h₂ ht) hμ
    rw [← hDform t hto] at this
    simp only [Pi.zero_apply] at hDt
    linarith
  have hμeq : ∀ t ∈ Icc 0 T, μ₁ t = μ₂ t := fun t ht => by
    apply ProbabilityMeasure.toMeasure_injective
    rw [(h₁.2.2.2.2.2.2.1 t ht).2.1, (h₂.2.2.2.2.2.2.1 t ht).2.1]
    congr 1
    funext x
    rw [hmeq x t ht]
  -- `u₁ = u₂` by the maximum principle
  have h12 := value_sub_nonpos h₁ h₂ hT hB₁' hB₂' hμeq
  have h21 := value_sub_nonpos h₂ h₁ hT hB₂' hB₁' fun t ht => (hμeq t ht).symm
  intro x t ht
  exact ⟨by linarith [h12 x t ht, h21 x t ht], hmeq x t ht⟩

end MathlibExt.GameTheory.MeanFieldGameSystem
