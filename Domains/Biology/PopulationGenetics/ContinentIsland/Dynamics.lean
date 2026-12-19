/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.ContinentIsland.Spectra
public import MathlibExt.Analysis.ODE.LinearizedStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stability and large-migration convergence -/

open Set Filter
open scoped Topology
open MathlibExt.Biology.PopulationGenetics.Linkage

@[expose] public section

namespace Domains.Biology.PopulationGenetics.ContinentIsland

/-- Lyapunov stability relative to feasible forward trajectories on the gamete simplex.

Source: Bürger and Akerman, [PMC3257863, §§3.1 and 3.4, equilibrium stability](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def Stable (R : Rates) (z : State) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u : ℝ → State, IsTrajectory R u → ‖u 0 - z‖ < δ →
      ∀ t ≥ 0, ‖u t - z‖ < ε

/-- Stability and convergence of all sufficiently close feasible forward trajectories.

Source: Bürger and Akerman, [PMC3257863, §3.1, local asymptotic stability](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def LocallyAsymptoticallyStable (R : Rates) (z : State) : Prop :=
  Stable R z ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ → State, IsTrajectory R u →
    ‖u 0 - z‖ < δ → Tendsto u atTop (𝓝 z)

/-- The correctly differentiated mean-fitness formula at zero migration is twice the
variance of the genic gamete score. It is nonnegative on the feasible region. The identity
uses (2.5), not the LD lower bound printed before (3.32).

Source: Bürger and Akerman, [PMC3257863, equations (2.3)–(2.5) and §3.4.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The variance formula is derived here by expansion of the four gamete terms. -/
theorem fitness_derivative_variance (R : Rates) (hm : R.m = 0) (z : State) :
    2 * R.a * field R z 0 + 2 * R.b * field R z 1 =
      2 * ∑ g, gametes z g * (score R g - (R.a * z 0 + R.b * z 1)) ^ 2 := by
  rw [sum_four]
  simp [field, hm, gametes, score]
  ring

/-- Mean fitness is nondecreasing at zero migration. No claim that its derivative vanishes
only at equilibria is needed for this inequality.

Source: Bürger and Akerman, [PMC3257863, §3.4.1 and equation (3.32)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

Nonnegativity is derived from the variance expansion. -/
theorem fitness_derivative_nonneg (R : Rates) (hm : R.m = 0) (z : State) (hz : Feasible z) :
    0 ≤ 2 * R.a * field R z 0 + 2 * R.b * field R z 1 := by
  rw [fitness_derivative_variance R hm z]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun g _ =>
    mul_nonneg ((feasible_iff_gametes z).1 hz g) (sq_nonneg _))

/-- The feasible LD coordinate satisfies `|D| ≤ p`, so convergence of the first allele
frequency to zero also controls LD, including at a nonhyperbolic endpoint.

Source: Bürger and Akerman, [PMC3257863, equations (2.3)–(2.4) and §3.4.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

This bound follows directly from the lower and upper LD constraints. -/
theorem abs_ld_le_first {z : State} (h : Feasible z) : |z 2| ≤ z 0 := by
  rw [abs_le]
  have hlo := (neg_le_neg (min_le_left (z 0 * z 1) ((1 - z 0) * (1 - z 1)))).trans h.lower
  have hhi := h.upper.trans (min_le_left _ _)
  constructor
  · nlinarith only [hlo, mul_nonneg h.p0 (sub_nonneg.mpr h.q1)]
  · nlinarith only [hhi, mul_nonneg h.p0 h.q0]

/-- Under `m ≥ α+β`, the two allele-frequency derivatives are at most `−α p²` and `−β q²`.
The inequalities remain valid at zero recombination and equality of the migration bound.

Source: Bürger and Akerman, [PMC3257863, §3.4.3 and equation (3.33)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The quadratic bounds are derived from the feasible LD constraints. -/
theorem largeMigration_bounds (R : Rates) (ha : 0 ≤ R.a) (hb : 0 ≤ R.b)
    (hm : R.a + R.b ≤ R.m) {z : State} (hz : Feasible z) :
    field R z 0 ≤ -R.a * (z 0) ^ 2 ∧ field R z 1 ≤ -R.b * (z 1) ^ 2 := by
  have hp : z 2 ≤ z 0 := (le_abs_self _).trans (abs_ld_le_first hz)
  have hq : z 2 ≤ z 1 := by
    have h := hz.upper.trans (min_le_right _ _)
    nlinarith only [h, mul_nonneg hz.p0 hz.q0]
  simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · nlinarith only [mul_nonneg hb (sub_nonneg.mpr hp),
      mul_nonneg hz.p0 (sub_nonneg.mpr hm)]
  · nlinarith only [mul_nonneg ha (sub_nonneg.mpr hq),
      mul_nonneg hz.q0 (sub_nonneg.mpr hm)]

private theorem antitone_of_nonpos {x v : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivAt x (v t) t) (hv : ∀ t ≥ 0, v t ≤ 0) :
    AntitoneOn x (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact hv t (interior_subset ht)

private theorem scalar_decay {x v : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hn : ∀ t ≥ 0, 0 ≤ x t) (hd : ∀ t ≥ 0, HasDerivAt x (v t) t)
    (hv : ∀ t ≥ 0, v t ≤ -a * (x t) ^ 2) : Tendsto x atTop (𝓝 0) := by
  have ham := antitone_of_nonpos hd (fun t ht => (hv t ht).trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hex : ∃ t ≥ 0, x t < ε := by
    by_contra! hbad
    let c := a * ε ^ 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hder (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => x s + c * s) (v t + c) t := by
      change HasDerivAt (x + (fun s : ℝ => c * s)) (v t + c) t
      simpa using (hd t ht).add ((hasDerivAt_id t).const_mul c)
    have hneg (t : ℝ) (ht : 0 ≤ t) : v t + c ≤ 0 := by
      dsimp [c]
      have hsq : ε ^ 2 ≤ (x t) ^ 2 := by nlinarith [hbad t ht, hn t ht]
      nlinarith only [hv t ht, mul_nonneg ha.le (sub_nonneg.mpr hsq)]
    have hshift := antitone_of_nonpos hder hneg
    let T := (x 0 + 1) / c
    have hzero := hn 0 le_rfl
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hbig := hshift (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show T ∈ Ici 0 from hT) hT
    have hprod : c * T = x 0 + 1 := by
      dsimp [T]
      rw [mul_comm, div_mul_cancel₀ _ hc.ne']
    linarith only [hbig, hprod, hn T hT]
  obtain ⟨T, hT, hsmall⟩ := hex
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn t (hT.trans ht))]
  exact (ham hT (hT.trans ht) ht).trans_lt hsmall

/-- Convergence to the continental state holds even at the nonhyperbolic point
`m = α+β`, `ρ = 0`.

Source: Bürger and Akerman, [PMC3257863, §3.4.3 and equation (3.33)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

Convergence is proved here from the scalar quadratic derivative bounds. -/
theorem continent_global_limit (R : Rates) (ha : 0 < R.a) (hb : 0 < R.b)
    (hm : R.a + R.b ≤ R.m) {u : ℝ → State} (hu : IsTrajectory R u) :
    Tendsto u atTop (𝓝 continent) := by
  have hp : Tendsto (fun t => u t 0) atTop (𝓝 0) :=
    scalar_decay ha (fun t ht => (hu.feasible t ht).p0)
      (fun t ht => hasDerivAt_pi.mp (hu.solves t ht) 0)
      (fun t ht => (largeMigration_bounds R ha.le hb.le hm (hu.feasible t ht)).1)
  have hq : Tendsto (fun t => u t 1) atTop (𝓝 0) :=
    scalar_decay hb (fun t ht => (hu.feasible t ht).q0)
      (fun t ht => hasDerivAt_pi.mp (hu.solves t ht) 1)
      (fun t ht => (largeMigration_bounds R ha.le hb.le hm (hu.feasible t ht)).2)
  have hD : Tendsto (fun t => u t 2) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => abs_ld_le_first (hu.feasible t ht)) hp
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i <;> simpa [continent] using (by first | exact hp | exact hq | exact hD)

/-- At large migration the continental equilibrium is stable as well as attracting.
The proof bounds every later distance by the larger of the two initial allele frequencies.

Source: Bürger and Akerman, [PMC3257863, §3.4.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

Lyapunov stability is derived here from monotonicity and the feasible LD bound. -/
theorem continent_global_stable (R : Rates) (ha : 0 < R.a) (hb : 0 < R.b)
    (hm : R.a + R.b ≤ R.m) : Stable R continent := by
  intro ε hε
  refine ⟨ε, hε, fun u hu hs t ht => ?_⟩
  have hC : continent = 0 := by ext i; fin_cases i <;> rfl
  simp only [hC, sub_zero] at hs ⊢
  have hInit := (pi_norm_lt_iff hε).1 hs
  have hp := antitone_of_nonpos (fun s hs' => hasDerivAt_pi.mp (hu.solves s hs') 0)
    (fun s hs' => ((largeMigration_bounds R ha.le hb.le hm (hu.feasible s hs')).1).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)))
  have hq := antitone_of_nonpos (fun s hs' => hasDerivAt_pi.mp (hu.solves s hs') 1)
    (fun s hs' => ((largeMigration_bounds R ha.le hb.le hm (hu.feasible s hs')).2).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _)))
  have hp' : u t 0 < ε := (hp (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht).trans_lt
    (le_abs_self _ |>.trans_lt (by simpa [Real.norm_eq_abs] using hInit 0))
  apply (pi_norm_lt_iff hε).2
  intro i
  fin_cases i
  · simpa [Real.norm_eq_abs, abs_of_nonneg (hu.feasible t ht).p0] using hp'
  · change ‖u t 1‖ < ε
    rw [Real.norm_eq_abs, abs_of_nonneg (hu.feasible t ht).q0]
    exact (hq (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht).trans_lt
      (le_abs_self _ |>.trans_lt (by simpa [Real.norm_eq_abs] using hInit 1))
  · rw [Real.norm_eq_abs]
    exact (abs_ld_le_first (hu.feasible t ht)).trans_lt hp'

/-- Every feasible stationary point with Hurwitz Jacobian is locally asymptotically stable
relative to the model's global forward solutions.

Source: Bürger and Akerman, [PMC3257863, §3.1, linearization arguments](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The nonlinear conclusion is derived using Atlas's linearized decay theorem. -/
theorem local_stability_of_hurwitz (R : Rates) (z : State) (he : IsEquilibrium R z)
    (hJ : (jacobian R z).IsHurwitz) : LocallyAsymptoticallyStable R z := by
  obtain ⟨δ, C, a, hδ, hC, ha, hdec⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
      he (hasFDerivAt_field R z) hJ
  constructor
  · intro ε hε
    refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), ?_⟩
    intro u hu hs t ht
    have h0 := hdec u hu.solves (hs.trans_le (min_le_left _ _)) t ht
    have hx : ‖u 0 - z‖ < ε / C := hs.trans_le (min_le_right _ _)
    have hexp : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ha.le ht))
    refine h0.trans_lt ?_
    calc
      _ ≤ C * ‖u 0 - z‖ :=
        mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hexp hC.le)
          (norm_nonneg _)
      _ < ε := by linarith [(lt_div_iff₀ hC).mp hx]
  · refine ⟨δ, hδ, fun u hu hs => ?_⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have he : Tendsto (fun t : ℝ => Real.exp (-(a * t))) atTop (𝓝 0) := by
      simpa only [neg_mul, Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.neg_mul_atTop (neg_lt_zero.mpr ha) tendsto_const_nhds tendsto_id)
    have hbound := (he.const_mul C).mul_const ‖u 0 - z‖
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hdec u hu.solves hs t ht)
      (by simpa using hbound)

/-- The continental state is locally asymptotically stable when migration is strictly above
both spectral thresholds. Stability at the large-migration equality is treated separately.

Source: Bürger and Akerman, [PMC3257863, §3.1.1, equations (3.3)–(3.4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem continent_local_stable (R : Rates) (hab : R.a ≤ R.b)
    (hm : max R.b (continentThreshold R) < R.m) : LocallyAsymptoticallyStable R continent :=
  local_stability_of_hurwitz R continent (continent_eq R) ((continent_hurwitz_iff R hab).2 hm)

/-- The second marginal state is locally asymptotically stable inside the open migration
window, with positive recombination. This does not assert instability at the exact threshold.

Source: Bürger and Akerman, [PMC3257863, §3.1.2, equations (3.9)–(3.13)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem secondEdge_local_stable (R : Rates) (hab : R.a ≤ R.b) (hm0 : 0 < R.m)
    (hm : R.m < R.b) (hr : 0 < R.r) (hthreshold : secondThreshold R < R.m) :
    LocallyAsymptoticallyStable R (secondEdge R) :=
  local_stability_of_hurwitz R _ (secondEdge_equilibrium R hm0 hm).2.2
    ((secondEdge_hurwitz_iff R hab hm0 hm hr).2 hthreshold)

/-- The coupling polymorphism is locally asymptotically stable whenever it is admissible
at zero recombination.

Source: Bürger and Akerman, [PMC3257863, §3.1.3 after equation (3.14)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
theorem couplingEdge_local_stable (R : Rates) (ha : 0 < R.a) (hb : 0 < R.b)
    (hm0 : 0 < R.m) (hm : R.m < R.a + R.b) (hr : R.r = 0) :
    LocallyAsymptoticallyStable R (couplingEdge R) :=
  local_stability_of_hurwitz R _ (couplingEdge_equilibrium R hr hm0 hm).2.2
    (couplingEdge_hurwitz R ha hb hm hr)

end Domains.Biology.PopulationGenetics.ContinentIsland
