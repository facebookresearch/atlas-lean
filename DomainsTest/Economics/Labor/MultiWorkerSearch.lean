/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Labor.MultiWorkerSearch
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the search economy with multi-worker firms

* An economy with production $y(n; z) = z \sqrt n$, vacancy cost $c(v) = v^2/2$, matching
  function $M(u, \bar v) = \sqrt{u \bar v}$, productivity $1$ for every entrant, and
  $r = k = \delta = s = b = 1$, $\varphi = 1/2$ satisfies the standing assumptions and
  Assumption 1, and its vacancy-filling rate agrees with the matching function's rates.
* The same costs and matching function with linear production $y(n; z) = z n$, $r = 1$,
  $k = 1/1944$, $\delta = 2$, $s = 1$, $b = 1/2$ and $\varphi = 1/2$ have a steady-state dynamic
  equilibrium with tightness $1$, entry rate $27$ and firm size density $486 (1 - 18 n)$ on
  $(0, 1/18]$: the equilibrium conditions can all hold at once.
-/

@[expose] public noncomputable section

namespace DomainsTest.Economics.Labor.MultiWorkerSearch

open MeasureTheory Set Filter Topology Domains.Economics.Labor.MultiWorkerSearch

/-- The economy with $y(n; z) = z \sqrt n$, $c(v) = v^2/2$, $M(u, \bar v) = \sqrt{u \bar v}$,
productivity $1$, $r = k = \delta = s = b = 1$ and $\varphi = 1/2$. -/
def sqrtEconomy : Economy where
  r := 1
  k := 1
  F := Measure.dirac 1
  y n z := z * √n
  c v := v ^ 2 / 2
  M u v := √(u * v)
  δ := 1
  s := 1
  b := 1
  φ := 1 / 2

-- The derivative of `z √n` at `n > 0`.
theorem hasDerivAt_mul_sqrt (z : ℝ) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun m => z * √m) (z * (1 / (2 * √n))) n :=
  (Real.hasDerivAt_sqrt hn.ne').const_mul z

-- The derivative of `v ^ 2 / 2` is `v`.
theorem deriv_half_sq : deriv (fun v : ℝ => v ^ 2 / 2) = id := by
  funext v
  have h := (hasDerivAt_pow 2 v).div_const 2
  rw [h.deriv]
  simp only [id]
  ring

theorem sqrtEconomy_assumptions : sqrtEconomy.Assumptions where
  r_nonneg := by norm_num [sqrtEconomy]
  isProbabilityMeasure_F := by
    change IsProbabilityMeasure (Measure.dirac (1 : ℝ))
    infer_instance
  F_Iic_zero := by
    change Measure.dirac (1 : ℝ) (Iic 0) = 0
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp
  strictMonoOn_y z hz a ha b _ hab :=
    mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ha hab) hz
  strictConcaveOn_y z hz := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have h := Real.strictConcaveOn_sqrt.2 hx hy hxy ha hb hab
    change a • (z * √x) + b • (z * √y) < z * √(a • x + b • y)
    simp only [smul_eq_mul] at h ⊢
    nlinarith [mul_lt_mul_of_pos_left h hz]
  continuousOn_y z _ := (continuous_const.mul Real.continuous_sqrt).continuousOn
  contDiffOn_y z _ := fun x hx =>
    (contDiffAt_const.mul (Real.contDiffAt_sqrt (ne_of_gt hx))).contDiffWithinAt
  y_zero z _ := by simp [sqrtEconomy]
  tendsto_deriv_y z _ := by
    refine ⟨0, by norm_num [sqrtEconomy], ?_⟩
    have hlim : Tendsto (fun n : ℝ => z * (1 / (2 * √n))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℝ => 2 * √n) atTop atTop :=
        Real.tendsto_sqrt_atTop.const_mul_atTop two_pos
      have := (tendsto_inv_atTop_zero.comp h2).const_mul z
      simpa [one_div] using this
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ((hasDerivAt_mul_sqrt z hn).deriv).symm
  strictMonoOn_y_productivity n hn a _ b _ hab :=
    mul_lt_mul_of_pos_right hab (Real.sqrt_pos.2 hn)
  strictMonoOn_c a ha b _ hab := by
    change a ^ 2 / 2 < b ^ 2 / 2
    have ha' : 0 ≤ a := ha
    nlinarith
  strictConvexOn_c := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have h := (strictConvexOn_pow (n := 2) le_rfl).2 hx hy hxy ha hb hab
    change (a • x + b • y) ^ 2 / 2 < a • (x ^ 2 / 2) + b • (y ^ 2 / 2)
    simp only [smul_eq_mul] at h ⊢
    linarith
  contDiffOn_c := ((contDiff_id.pow 2).div_const 2).contDiffOn
  tendsto_deriv_c_zero := by
    change Tendsto (deriv fun v : ℝ => v ^ 2 / 2) (𝓝[>] 0) (𝓝 0)
    rw [deriv_half_sq]
    exact tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
  tendsto_deriv_c_atTop := by
    change Tendsto (deriv fun v : ℝ => v ^ 2 / 2) atTop atTop
    rw [deriv_half_sq]
    exact tendsto_id
  M_smul u v a hu hv ha := by
    change √(a * u * (a * v)) = a * √(u * v)
    rw [show a * u * (a * v) = a ^ 2 * (u * v) by ring, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
  M_lt_left u v a hu hv ha := by
    change √(a * u * v) < a * √(u * v)
    have hs : 1 < √a := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt zero_le_one ha
    have hsq : √a * √a = a := Real.mul_self_sqrt (by linarith)
    have huv : 0 < √(u * v) := Real.sqrt_pos.2 (mul_pos hu hv)
    have hlt : √a < a := by nlinarith
    rw [show a * u * v = a * (u * v) by ring, Real.sqrt_mul (by linarith)]
    exact mul_lt_mul_of_pos_right hlt huv
  M_lt_right u v a hu hv ha := by
    change √(u * (a * v)) < a * √(u * v)
    have hs : 1 < √a := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt zero_le_one ha
    have hsq : √a * √a = a := Real.mul_self_sqrt (by linarith)
    have huv : 0 < √(u * v) := Real.sqrt_pos.2 (mul_pos hu hv)
    have hlt : √a < a := by nlinarith
    rw [show u * (a * v) = a * (u * v) by ring, Real.sqrt_mul (by linarith)]
    exact mul_lt_mul_of_pos_right hlt huv
  δ_pos := by norm_num [sqrtEconomy]
  s_pos := by norm_num [sqrtEconomy]
  b_pos := by norm_num [sqrtEconomy]
  φ_mem := by norm_num [sqrtEconomy]

/-- At tightness $1$, a vacancy meets workers at rate $1$, which is
$M(u, u)/u$ for every $u > 0$. -/
theorem sqrtEconomy_q_one : sqrtEconomy.q 1 = 1 ∧
    ∀ u, 0 < u → sqrtEconomy.q (u / u) = sqrtEconomy.M u u / u := by
  refine ⟨by simp [Economy.q, sqrtEconomy], fun u hu => ?_⟩
  exact (sqrtEconomy.q_div sqrtEconomy_assumptions.M_smul hu hu).1

-- `ν · (d/dν)(z √ν) = (z/2) √ν` for every real `ν`.
theorem mul_deriv_mul_sqrt (z ν : ℝ) : ν * deriv (fun m => z * √m) ν = z / 2 * √ν := by
  rcases lt_trichotomy ν 0 with hν | rfl | hν
  · have hzero : (fun m => z * √m) =ᶠ[𝓝 ν] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hν] with m hm
      simp [Real.sqrt_eq_zero'.2 (le_of_lt hm)]
    rw [hzero.deriv_eq, deriv_const, Real.sqrt_eq_zero'.2 hν.le]
    ring
  · simp
  · rw [(hasDerivAt_mul_sqrt z hν).deriv]
    have hs : 0 < √ν := Real.sqrt_pos.2 hν
    have hsq : √ν * √ν = ν := Real.mul_self_sqrt hν.le
    field_simp
    rw [sq, hsq]
    ring

/-- Assumption 1 holds for $y(n; z) = z \sqrt n$ with $arphi = 1/2$: there
$n^{-1} \int_0^n 
u\, y'(
u; z)\, d
u = (z/3) \sqrt n 	o 0$. -/
theorem sqrtEconomy_assumption1 : sqrtEconomy.Assumption1 := by
  intro z _
  have hexp : (1 - sqrtEconomy.φ) / sqrtEconomy.φ = 1 := by norm_num [sqrtEconomy]
  have hy : (fun ν => ν ^ ((1 - sqrtEconomy.φ) / sqrtEconomy.φ) *
      deriv (fun m => sqrtEconomy.y m z) ν) = fun ν => z / 2 * √ν := by
    funext ν
    rw [hexp, Real.rpow_one]
    exact mul_deriv_mul_sqrt z ν
  rw [hy, hexp]
  refine ⟨fun n _ => (continuous_const.mul Real.continuous_sqrt).intervalIntegrable 0 n, ?_⟩
  have hint : ∀ n : ℝ, 0 < n →
      n ^ (-(1 : ℝ)) * ∫ ν in (0 : ℝ)..n, z / 2 * √ν = z / 3 * n ^ (1 / 2 : ℝ) := by
    intro n hn
    have hsq : ∀ ν : ℝ, √ν = ν ^ (1 / 2 : ℝ) := fun ν => Real.sqrt_eq_rpow ν
    simp_rw [hsq]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), Real.rpow_neg_one]
    have h32 : n ^ (1 / 2 + 1 : ℝ) = n ^ (1 / 2 : ℝ) * n := by
      rw [Real.rpow_add hn, Real.rpow_one]
    rw [h32]
    field_simp
    ring
  have hlim : Tendsto (fun n : ℝ => z / 3 * n ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun n : ℝ => z / 3 * n ^ (1 / 2 : ℝ)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num)))
    have h0 : z / 3 * (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := by
      rw [Real.zero_rpow (by norm_num), mul_zero]
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hc.tendsto
    rwa [h0] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with n hn
  exact (hint n hn).symm

/-! ### A steady-state dynamic equilibrium of a linear economy -/

/-- The economy with linear production $y(n; z) = z n$, $c(v) = v^2/2$,
$M(u, \bar v) = \sqrt{u \bar v}$, productivity $1$, $r = 1$, $k = 1/1944$, $\delta = 2$,
$s = 1$, $b = 1/2$ and $\varphi = 1/2$. It lies outside the standing assumptions, as production
is linear. -/
def linearEconomy : Economy where
  r := 1
  k := 1 / 1944
  F := Measure.dirac 1
  y n z := z * n
  c v := v ^ 2 / 2
  M u v := √(u * v)
  δ := 2
  s := 1
  b := 1 / 2
  φ := 1 / 2

-- The steady-state firm size density `486 (1 - 18 n)` on `(0, 1/18]`.
def linearDensity (n : ℝ) : ℝ := (Ioc 0 (1 / 18)).indicator (fun m => 486 * (1 - 18 * m)) n

/-- The steady state of `linearEconomy`: tightness $1$, $V^u = 5/9$, $J(n) = n/18 + 1/1944$,
$V = 11/18$, $v = 1/18$, $w = 7/9$, the density $486 (1 - 18 n)$ on $(0, 1/18]$ and entry rate
$27$. -/
def linearAllocation : Allocation where
  θ _ := 1
  Vu _ := 5 / 9
  J n _ _ := n / 18 + 1 / 1944
  V _ _ _ := 11 / 18
  v _ _ _ := 1 / 18
  w _ _ _ := 7 / 9
  g n _ _ := linearDensity n
  e _ := 27

theorem linearEconomy_q_one : linearEconomy.q 1 = 1 := by
  simp [Economy.q, linearEconomy]

theorem linearEconomy_firmMeasure :
    linearEconomy.firmMeasure = (volume.restrict (Ioi 0)).map (fun x : ℝ => (x, (1 : ℝ))) :=
  Measure.prod_dirac _

theorem integral_firmMeasure (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂linearEconomy.firmMeasure = ∫ x in Ioi 0, f (x, 1) := by
  rw [linearEconomy_firmMeasure, (measurableEmbedding_prod_mk_right (1 : ℝ)).integral_map]

theorem integrable_firmMeasure {f : ℝ × ℝ → ℝ} (hf : IntegrableOn (fun x => f (x, 1)) (Ioi 0)) :
    Integrable f linearEconomy.firmMeasure := by
  rw [linearEconomy_firmMeasure, (measurableEmbedding_prod_mk_right (1 : ℝ)).integrable_map_iff]
  exact hf

theorem mul_linearDensity (φ : ℝ → ℝ) :
    (fun x => φ x * linearDensity x) =
      (Ioc 0 (1 / 18)).indicator (fun x => φ x * (486 * (1 - 18 * x))) := by
  funext x
  simp only [linearDensity, Set.indicator_mul_right]

theorem restrict_Ioc_Ioi :
    (volume.restrict (Ioi (0 : ℝ))).restrict (Ioc 0 (1 / 18)) =
      volume.restrict (Ioc 0 (1 / 18)) := by
  rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 Ioc_subset_Ioi_self]

theorem integral_mul_linearDensity (φ : ℝ → ℝ) :
    ∫ x in Ioi 0, φ x * linearDensity x = ∫ x in (0 : ℝ)..1 / 18, φ x * (486 * (1 - 18 * x)) := by
  rw [mul_linearDensity, integral_indicator measurableSet_Ioc, restrict_Ioc_Ioi,
    intervalIntegral.integral_of_le (by norm_num)]

theorem integrableOn_mul_linearDensity {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun x => φ x * linearDensity x) (Ioi 0) := by
  rw [IntegrableOn, mul_linearDensity, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
    restrict_Ioc_Ioi]
  exact ((hφ.mul (continuous_const.mul (continuous_const.sub
    (continuous_const.mul continuous_id)))).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem integral_const_mul_density (c : ℝ) :
    ∫ x in (0 : ℝ)..1 / 18, c * (486 * (1 - 18 * x)) = 27 / 2 * c := by
  have h : ∀ x ∈ uIcc (0 : ℝ) (1 / 18),
      HasDerivAt (fun x : ℝ => c * (486 * x - 4374 * x ^ 2)) (c * (486 * (1 - 18 * x))) x := by
    intro x _
    have h1 := ((hasDerivAt_id' x).const_mul 486).sub ((hasDerivAt_pow 2 x).const_mul 4374)
    convert h1.const_mul c using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_const.mul (continuous_const.mul (continuous_const.sub
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
  ring

theorem integral_id_mul_density :
    ∫ x in (0 : ℝ)..1 / 18, x * (486 * (1 - 18 * x)) = 1 / 4 := by
  have h : ∀ x ∈ uIcc (0 : ℝ) (1 / 18),
      HasDerivAt (fun x : ℝ => 243 * x ^ 2 - 2916 * x ^ 3) (x * (486 * (1 - 18 * x))) x := by
    intro x _
    have h1 := ((hasDerivAt_pow 2 x).const_mul 243).sub ((hasDerivAt_pow 3 x).const_mul 2916)
    convert h1 using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_id.mul (continuous_const.mul (continuous_const.sub
      (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
  norm_num

-- On `(0, 1/18)` the density is `486 (1 - 18 n)` near `n`; above `1/18` it is `0` near `n`.
theorem linearDensity_eventuallyEq_of_lt {n : ℝ} (h0 : 0 < n) (h1 : n < 1 / 18) :
    linearDensity =ᶠ[𝓝 n] fun m => 486 * (1 - 18 * m) := by
  filter_upwards [isOpen_Ioo.mem_nhds (show n ∈ Ioo 0 (1 / 18) from ⟨h0, h1⟩)] with m hm
  exact Set.indicator_of_mem (Ioo_subset_Ioc_self hm) _

theorem linearDensity_eventuallyEq_of_gt {n : ℝ} (h1 : 1 / 18 < n) :
    linearDensity =ᶠ[𝓝 n] fun _ => 0 := by
  filter_upwards [Ioi_mem_nhds h1] with m hm
  simp only [linearDensity]
  exact Set.indicator_of_notMem (fun (h : m ∈ Ioc (0 : ℝ) (1 / 18)) => absurd h.2 (not_le.2 hm)) _

theorem linearDensity_nonneg (n : ℝ) : 0 ≤ linearDensity n := by
  unfold linearDensity
  by_cases h : n ∈ Ioc 0 (1 / 18)
  · rw [Set.indicator_of_mem h]
    have := h.2
    nlinarith
  · rw [Set.indicator_of_notMem h]

/-- The steady state `linearAllocation` is a dynamic equilibrium of `linearEconomy`. -/
theorem linearAllocation_isDynamicEquilibrium :
    linearEconomy.IsDynamicEquilibrium linearAllocation := by
  intro t _
  have hq := linearEconomy_q_one
  have hvg : ∫ p, linearAllocation.v p.1 t p.2 * linearAllocation.g p.1 t p.2
      ∂linearEconomy.firmMeasure = 3 / 4 := by
    rw [integral_firmMeasure]
    change ∫ x in Ioi 0, (fun _ => (1 / 18 : ℝ)) x * linearDensity x = 3 / 4
    rw [integral_mul_linearDensity, integral_const_mul_density]
    norm_num
  have hsg : ∫ p, (linearAllocation.V p.1 t p.2 - linearAllocation.Vu t) *
      linearAllocation.v p.1 t p.2 * linearAllocation.g p.1 t p.2
      ∂linearEconomy.firmMeasure = 1 / 24 := by
    rw [integral_firmMeasure]
    change ∫ x in Ioi 0, (fun _ => ((11 / 18 - 5 / 9) * (1 / 18) : ℝ)) x * linearDensity x =
      1 / 24
    rw [integral_mul_linearDensity, integral_const_mul_density]
    norm_num
  have hng : ∫ p, p.1 * linearAllocation.g p.1 t p.2 ∂linearEconomy.firmMeasure = 1 / 4 := by
    rw [integral_firmMeasure]
    change ∫ x in Ioi 0, (fun x => x) x * linearDensity x = 1 / 4
    rw [integral_mul_linearDensity, integral_id_mul_density]
  have hvg_int : Integrable (fun p : ℝ × ℝ => linearAllocation.v p.1 t p.2 *
      linearAllocation.g p.1 t p.2) linearEconomy.firmMeasure :=
    integrable_firmMeasure (integrableOn_mul_linearDensity (φ := fun _ => (1 / 18 : ℝ))
      continuous_const)
  have hsg_int : Integrable (fun p : ℝ × ℝ => (linearAllocation.V p.1 t p.2 -
      linearAllocation.Vu t) * linearAllocation.v p.1 t p.2 * linearAllocation.g p.1 t p.2)
      linearEconomy.firmMeasure :=
    integrable_firmMeasure (integrableOn_mul_linearDensity
      (φ := fun _ => ((11 / 18 - 5 / 9) * (1 / 18) : ℝ)) continuous_const)
  have hng_int : Integrable (fun p : ℝ × ℝ => p.1 * linearAllocation.g p.1 t p.2)
      linearEconomy.firmMeasure :=
    integrable_firmMeasure (integrableOn_mul_linearDensity (φ := fun x => x) continuous_id)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the value equations, bargaining and optimal vacancies, at productivity `1`
    change ∀ᵐ z ∂(Measure.dirac (1 : ℝ)), _
    rw [ae_dirac_eq, Filter.eventually_pure]
    refine ⟨?_, fun n _ => ?_⟩
    · exact (((continuous_id.div_const 18).add continuous_const).continuousAt).continuousWithinAt
    have hJn : HasDerivAt (fun m => linearAllocation.J m t 1) (1 / 18) n :=
      ((hasDerivAt_id' n).div_const 18).add_const _
    have hJt : HasDerivAt (fun τ => linearAllocation.J n τ 1) 0 t :=
      hasDerivAt_const t (n / 18 + 1 / 1944 : ℝ)
    have hVn : HasDerivAt (fun m => linearAllocation.V m t 1) 0 n :=
      hasDerivAt_const n (11 / 18 : ℝ)
    have hVt : HasDerivAt (fun τ => linearAllocation.V n τ 1) 0 t :=
      hasDerivAt_const t (11 / 18 : ℝ)
    have hθ : linearAllocation.θ t = 1 := rfl
    have hgreat : IsGreatest ((fun v => -linearEconomy.c v + linearEconomy.q
        (linearAllocation.θ t) * v * deriv (fun m => linearAllocation.J m t 1) n) '' Ici 0)
        (1 / 648) := by
      rw [hJn.deriv, hθ, hq]
      refine ⟨⟨1 / 18, by norm_num, by norm_num [linearEconomy]⟩, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      change -(v ^ 2 / 2) + 1 * v * (1 / 18) ≤ 1 / 648
      nlinarith [sq_nonneg (v - 1 / 18)]
    refine ⟨⟨hJn.differentiableAt, hJt.differentiableAt, 1 / 648, hgreat, ?_⟩,
      ⟨hVn.differentiableAt, hVt.differentiableAt, ?_⟩, ⟨hJn.differentiableAt, ?_⟩, ?_, ?_⟩
    · rw [hJn.deriv, hJt.deriv]
      change (1 + 2) * (n / 18 + 1 / 1944) - 0 = 1 * n - n * (7 / 9) - 1 * n * (1 / 18) + 1 / 648
      ring
    · rw [hVn.deriv, hVt.deriv]
      change 1 * (11 / 18) - 0 = 7 / 9 + (1 + 2) * (5 / 9 - 11 / 18) +
        linearEconomy.q 1 * (1 / 18) * 0 - 1 * n * 0
      ring
    · rw [hJn.deriv]
      change 1 / 2 * (1 / 18) = (1 - 1 / 2) * (11 / 18 - 5 / 9)
      norm_num
    · change (1 / 18 : ℝ) ∈ Ici 0
      norm_num
    · intro v _
      have hv := hgreat.2 ⟨v, ‹_›, rfl⟩
      rw [hJn.deriv, hθ, hq] at hv ⊢
      change -(v ^ 2 / 2) + 1 * v * (1 / 18) ≤ -((1 / 18) ^ 2 / 2) + 1 * (1 / 18) * (1 / 18)
      nlinarith [sq_nonneg (v - 1 / 18)]
  · -- the unemployed worker's value equation
    have hVu : HasDerivAt linearAllocation.Vu 0 t := hasDerivAt_const t (5 / 9 : ℝ)
    refine ⟨hVu.differentiableAt, hvg_int, hsg_int, ?_⟩
    rw [hsg, hvg, hVu.deriv]
    change 1 * (5 / 9) - 0 = 1 / 2 + 1 * linearEconomy.q 1 * (1 / 24 / (3 / 4))
    rw [hq]
    norm_num
  · -- free entry
    refine ⟨?_, ?_, fun _ => ?_⟩
    · change Integrable (fun _ => (0 / 18 + 1 / 1944 : ℝ)) (Measure.dirac (1 : ℝ))
      exact integrable_const _
    · change ∫ _, (0 / 18 + 1 / 1944 : ℝ) ∂Measure.dirac (1 : ℝ) ≤ 1 / 1944
      simp
    · change ∫ _, (0 / 18 + 1 / 1944 : ℝ) ∂Measure.dirac (1 : ℝ) = 1 / 1944
      simp
  · change (0 : ℝ) ≤ 27
    norm_num
  · -- the evolution of the density and entry
    change ∀ᵐ z ∂(Measure.dirac (1 : ℝ)), _
    rw [ae_dirac_eq, Filter.eventually_pure]
    have hflow : ∀ m, linearEconomy.sizeFlow linearAllocation m t 1 =
        (1 / 18 - m) * linearDensity m := by
      intro m
      change (linearEconomy.q 1 * (1 / 18) - 1 * m) * linearDensity m = _
      rw [hq]
      ring
    refine ⟨?_, ?_⟩
    · have hne : ∀ᵐ n ∂(volume : Measure ℝ), n ≠ 1 / 18 := by
        have := compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure ℝ)) (1 / 18 : ℝ))
        filter_upwards [this] with n hn
        exact hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with n hn hne
      have hgt : HasDerivAt (fun τ => linearAllocation.g n τ 1) 0 t :=
        hasDerivAt_const t (linearDensity n)
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have hev : (fun m => linearEconomy.sizeFlow linearAllocation m t 1) =ᶠ[𝓝 n]
            fun m => (1 / 18 - m) * (486 * (1 - 18 * m)) := by
          filter_upwards [linearDensity_eventuallyEq_of_lt hn hlt] with m hm
          rw [hflow, hm]
        have hd : HasDerivAt (fun m => (1 / 18 - m) * (486 * (1 - 18 * m)))
            (-972 * (1 - 18 * n)) n := by
          have h1 := ((hasDerivAt_id' n).const_sub (1 / 18 : ℝ)).mul
            ((((hasDerivAt_id' n).const_mul (18 : ℝ)).const_sub (1 : ℝ)).const_mul (486 : ℝ))
          convert h1 using 1
          ring
        have hΦ := hd.congr_of_eventuallyEq hev
        refine ⟨linearDensity_nonneg n, hgt.differentiableAt, hΦ.differentiableAt, ?_⟩
        rw [hgt.deriv, hΦ.deriv]
        change (0 : ℝ) = -(-972 * (1 - 18 * n)) - 2 * linearDensity n
        rw [(linearDensity_eventuallyEq_of_lt hn hlt).eq_of_nhds]
        ring
      · have hev : (fun m => linearEconomy.sizeFlow linearAllocation m t 1) =ᶠ[𝓝 n]
            fun _ => 0 := by
          filter_upwards [linearDensity_eventuallyEq_of_gt hgt'] with m hm
          rw [hflow, hm, mul_zero]
        have hΦ := (hasDerivAt_const n (0 : ℝ)).congr_of_eventuallyEq hev
        refine ⟨linearDensity_nonneg n, hgt.differentiableAt, hΦ.differentiableAt, ?_⟩
        rw [hgt.deriv, hΦ.deriv]
        change (0 : ℝ) = -0 - 2 * linearDensity n
        rw [(linearDensity_eventuallyEq_of_gt hgt').eq_of_nhds]
        ring
    · have hc : Tendsto (fun m : ℝ => (1 / 18 - m) * (486 * (1 - 18 * m))) (𝓝[>] 0)
          (𝓝 ((1 / 18 - 0) * (486 * (1 - 18 * 0)))) :=
        tendsto_nhdsWithin_of_tendsto_nhds (((continuous_const.sub continuous_id).mul
          (continuous_const.mul (continuous_const.sub
            (continuous_const.mul continuous_id)))).tendsto 0)
      have h27 : ((1 / 18 - 0) * (486 * (1 - 18 * 0)) : ℝ) = linearAllocation.e t := by
        change ((1 / 18 - 0) * (486 * (1 - 18 * 0)) : ℝ) = 27
        norm_num
      rw [h27] at hc
      refine hc.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 18 by norm_num)] with m hm
      rw [hflow, (linearDensity_eventuallyEq_of_lt hm.1 hm.2).eq_of_nhds]
  · -- consistency of tightness
    refine ⟨hng_int, ?_, ?_, ?_⟩
    · rw [hng]
      norm_num
    · rw [hvg]
      norm_num
    · rw [hvg, hng]
      change (1 : ℝ) = 3 / 4 / (1 - 1 / 4)
      norm_num

end DomainsTest.Economics.Labor.MultiWorkerSearch
