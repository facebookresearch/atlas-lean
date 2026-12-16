/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Drift, mobility and conductivity in the relaxation-time model

The probability of seeing no collision in the preceding interval determines the law of the
age of the last collision. Averaging the velocity then gives the drift for every constant force.
Only the past counts and the first moment of the last post-collision velocity enter this
calculation; the hypotheses on the full histories describe the stationary model.

## References

* [R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, vol. I
  (§§43-3–43-4, Eqs. 43.13–43.20)][feynman2010lectures1] gives the physical drift and mobility
  formulas and the corresponding conductance. Here the exponential age law is derived from the
  Poisson collision assumption, and conductivity is expressed in terms of current density.
-/

namespace WantedExt.Physics

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

-- A count is the increment from time zero.
private theorem count_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℝ≥0}
    {N : ℝ≥0 → Ω → ℕ} (hN : IsPoissonProcess N r P) (t : ℝ≥0) :
    HasLaw (N t) (poissonMeasure (r * t)) P := by
  have h := hN.hasLaw_sub (s := 0) (t := t) zero_le
  rw [tsub_zero] at h
  apply h.congr
  filter_upwards [hN.ae_zero] with ω h0
  simp [h0]

-- The joint law of a post-collision velocity and the two counts factors into three marginals.
private theorem marked_counts_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {r : ℝ≥0} {N M : ℝ≥0 → Ω → ℕ} {U : ℤ → Ω → Fin d → ℝ}
    (hN : IsPoissonProcess N r P) (hM : IsPoissonProcess M r P)
    (hNM : IndepFun (fun ω t ↦ N t ω) (fun ω t ↦ M t ω) P)
    (hind : IndepFun (fun ω k ↦ U k ω) (fun ω ↦ ((fun t ↦ N t ω), (fun t ↦ M t ω))) P)
    (k : ℤ) (hU : AEMeasurable (U k) P) (t s : ℝ≥0) :
    HasLaw (fun ω ↦ (U k ω, N t ω, M s ω))
      ((P.map (U k)).prod ((poissonMeasure (r * t)).prod (poissonMeasure (r * s)))) P := by
  have hcounts := (hNM.comp (measurable_pi_apply t) (measurable_pi_apply s)).hasLaw_prod
    (count_hasLaw hN t) (count_hasLaw hM s)
  exact (hind.comp (measurable_pi_apply k) (((measurable_pi_apply t).comp measurable_fst).prodMk
    ((measurable_pi_apply s).comp measurable_snd))).hasLaw_prod (hasLaw_map hU) hcounts

-- At nonnegative thresholds the age tail is the zero-count probability. Its value at zero
-- also determines the CDF at negative thresholds by monotonicity.
private theorem age_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0 < r) {N : ℝ≥0 → Ω → ℕ}
    (hN : ∀ t, HasLaw (N t) (poissonMeasure (r.toNNReal * t)) P)
    {age : Ω → ℝ} (hm : AEMeasurable age P)
    (ha : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : ℝ) < age ω ↔ N t ω = 0) : HasLaw age (expMeasure r) P := by
  have := isProbabilityMeasure_expMeasure hr
  have hc (t : ℝ≥0) : cdf (P.map age) t = 1 - Real.exp (-(r * t)) := by
    have htail : (P.map age).real (Ioi (t : ℝ)) = Real.exp (-(r * t)) := calc
      _ = P.real {ω | (t : ℝ) < age ω} := map_measureReal_apply_of_aemeasurable hm measurableSet_Ioi
      _ = P.real {ω | N t ω = 0} := measureReal_congr (ha t)
      _ = (poissonMeasure (r.toNNReal * t)).real {0} :=
        (hN t).measureReal_eq (p := fun k ↦ k = 0) (measurableSet_singleton 0)
      _ = _ := by simp [poissonMeasure_real_singleton, Real.coe_toNNReal _ hr.le]
    rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ, htail]
  refine ⟨hm, Measure.eq_of_cdf _ _ ?_⟩
  ext x
  rw [cdf_expMeasure_eq hr]
  split_ifs with hx
  · exact hc ⟨x, hx⟩
  · have h0 : cdf (P.map age) 0 = 0 := by simpa using hc 0
    exact le_antisymm (((monotone_cdf _) (le_of_not_ge hx)).trans h0.le) (cdf_nonneg _ _)

-- Adding an integrable acceleration increment preserves the uniform bound on mean speed.
private theorem shifted_speed_bound {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    {P : Measure Ω} {U : ℤ → Ω → V} {g : Ω → V} (hU : ∀ k, Integrable (U k) P)
    (hC : ∃ C : ℝ, ∀ k, ∫ ω, ‖U k ω‖ ∂P ≤ C) (hg : Integrable g P) :
    ∃ B : ℝ, ∀ k, ∫⁻ ω, ‖U k ω + g ω‖ₑ ∂P ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC⟩ := hC
  refine ⟨C + ∫ ω, ‖g ω‖ ∂P, fun k ↦ ?_⟩
  have hi : Integrable (fun ω ↦ U k ω + g ω) P := (hU k).add hg
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ ω, ‖U k ω‖ + ‖g ω‖ ∂P :=
      integral_mono hi.norm ((hU k).norm.add hg.norm) (fun ω ↦ norm_add_le _ _)
    _ ≤ _ := by rw [integral_add (hU k).norm hg.norm]; exact add_le_add (hC k) le_rfl

-- Number density and mechanical mobility are nonnegative. The two uses of charge, once for
-- the force and once for the current, give a nonnegative conductivity for either sign of charge.
private theorem carrier_current {d : ℕ} (n μ : ℝ≥0) (q : ℝ) (E : Fin d → ℝ) :
    ((n : ℝ) * q) • ((μ : ℝ) • (q • E)) = ((n * (q ^ 2).toNNReal * μ : ℝ≥0) : ℝ) • E := by
  simp only [smul_smul, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg q)]
  congr 1
  ring

/-- In the stationary relaxation-time model, carriers of mass `m > 0` collide at Poisson times
of rate `1 / τ`, with `τ > 0`. At an observation time chosen as the origin, `Npast t` counts
collisions in `[-t, 0)` and `Nfuture t` in `(0, t]`; these are independent Poisson processes.
The measurable age `age` is the time since the last collision: `age > t` exactly when there
was no collision in `[-t, 0)`. Post-collision velocities `U k`, indexed chronologically by
integers with `U 0` belonging to the last collision before the origin, are independent of
both collision histories, have mean zero, and have uniformly bounded expected norm.
Integrability states finite mean speed explicitly. No identical-distribution assumption
on the velocities is needed. Velocities and forces have `d` real components.

Between collisions the acceleration is `F / m`, so the observed velocity under any constant
force `F` is `U 0 + (age / m) • F`. The stationary age has exponential law of rate `1 / τ`,
is integrable, and has mean `τ`. Consequently the mean drift is `(τ / m) • F`, and the
mechanical mobility `μ = τ / m` satisfies `v_d = μ • F`, including zero force. Each nonzero
force component gives `μ = v_d / F`; with `d = 1` this is the scalar-force refinement.
For number density `n ≥ 0`, charge `q`, electric force `F = q • E`, and current density
`j = (n * q) • v_d`, Ohm's law is `j = σ • E`, where `σ = n * q ^ 2 * τ / m`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 43-3 and 43-4,
Eqs. (43.13)–(43.20), https://www.feynmanlectures.caltech.edu/I_43.html. The Poisson
collision model and uniform mean-speed bound are the relaxation-time model specified here;
positive mass, nonnegative number density and measurability are explicit physical and
probabilistic conditions. -/
public theorem relaxation_time_drift_mobility_conductivity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} {m τ n q : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hn : 0 ≤ n)
    (Npast Nfuture : ℝ≥0 → Ω → ℕ)
    (hPast : IsPoissonProcess Npast (Real.toNNReal (1 / τ)) P)
    (hFuture : IsPoissonProcess Nfuture (Real.toNNReal (1 / τ)) P)
    (hPastFuture : IndepFun (fun ω t ↦ Npast t ω) (fun ω t ↦ Nfuture t ω) P)
    (age : Ω → ℝ) (hAgeMeas : AEMeasurable age P)
    (hAge : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : ℝ) < age ω ↔ Npast t ω = 0)
    (U : ℤ → Ω → Fin d → ℝ)
    (hVelocityIntegrable : ∀ k : ℤ, Integrable (U k) P)
    (hVelocityMean : ∀ k : ℤ, ∫ ω, U k ω ∂P = 0)
    (hMeanSpeed : ∃ C : ℝ, ∀ k : ℤ, ∫ ω, ‖U k ω‖ ∂P ≤ C)
    (hVelocityTimes : IndepFun (fun ω k ↦ U k ω)
      (fun ω ↦ ((fun t ↦ Npast t ω), (fun t ↦ Nfuture t ω))) P) :
    let velocity : (Fin d → ℝ) → Ω → Fin d → ℝ :=
      fun F ω ↦ U 0 ω + (age ω / m) • F
    let vd : (Fin d → ℝ) → Fin d → ℝ := fun F ↦ ∫ ω, velocity F ω ∂P
    let μ : ℝ := τ / m
    let σ : ℝ := n * q ^ 2 * τ / m
    HasLaw age (expMeasure (1 / τ)) P ∧
    Integrable age P ∧
    (∫ ω, age ω ∂P) = τ ∧
    (∀ F : Fin d → ℝ,
      Integrable (velocity F) P ∧
      vd F = ((∫ ω, age ω ∂P) / m) • F ∧
      vd F = (τ / m) • F ∧
      vd F = μ • F ∧
      ∀ i : Fin d, vd F i = F i * τ / m ∧ (F i ≠ 0 → μ = vd F i / F i)) ∧
    vd 0 = 0 ∧
    ∀ E : Fin d → ℝ,
      let F : Fin d → ℝ := q • E
      let j : Fin d → ℝ := (n * q) • vd F
      j = σ • E := by
  intro velocity vd μ σ
  have hr := one_div_pos.mpr hτ
  have hmarked := marked_counts_hasLaw hPast hFuture hPastFuture hVelocityTimes 0
    (hVelocityIntegrable 0).aemeasurable
  have hLaw := age_hasLaw hr (fun t ↦ measurePreserving_fst.fun_comp_hasLaw
    (measurePreserving_snd.fun_comp_hasLaw (hmarked t t))) hAgeMeas hAge
  have hi := hLaw.integrable_of_expMeasure hr
  have hmean : (∫ ω, age ω ∂P) = τ := by simpa using hLaw.integral_eq_inv_of_expMeasure hr
  have hforce (F : Fin d → ℝ) := (hi.div_const m).smul_const F
  have hdrift (F : Fin d → ℝ) : vd F = ((∫ ω, age ω ∂P) / m) • F := by
    dsimp only [vd, velocity]
    rw [integral_add (hVelocityIntegrable 0) (hforce F), hVelocityMean, zero_add,
      integral_smul_const, integral_div]
  have hmob (F : Fin d → ℝ) : vd F = μ • F := by rw [hdrift, hmean]
  refine ⟨hLaw, hi, hmean, ?_, (hmob 0).trans (smul_zero μ), ?_⟩
  · intro F
    obtain ⟨B, hB⟩ := shifted_speed_bound hVelocityIntegrable hMeanSpeed (hforce F)
    have hv : Integrable (velocity F) P := ⟨(hVelocityIntegrable 0).1.add (hforce F).1,
      (hB 0).trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hv, hdrift F, hmob F, hmob F, ?_⟩
    intro i
    rw [hmob, Pi.smul_apply, smul_eq_mul]
    exact ⟨by dsimp [μ]; ring, fun h ↦ (eq_div_iff h).mpr rfl⟩
  · intro E
    dsimp only
    let density : ℝ≥0 := ⟨n, hn⟩
    let mobility : ℝ≥0 := ⟨μ, div_nonneg hτ.le hm.le⟩
    have hσ : ((density * (q ^ 2).toNNReal * mobility : ℝ≥0) : ℝ) = σ := by
      rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg q)]
      exact (mul_div_assoc (n * q ^ 2) τ m).symm
    rw [hmob, ← hσ]
    exact carrier_current density mobility q E

end WantedExt.Physics
