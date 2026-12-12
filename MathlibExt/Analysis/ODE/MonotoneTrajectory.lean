/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Analysis.Calculus.IntervalInverseDerivative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Changing the independent variable of a planar trajectory

The inverse and the reparametrised second component are differentiated on the actual image of the
first component, not on a larger presumed range. An integrable bound on the derivative on a full
ray gives a finite limit; for the inverse time this is the integral comparison for explosion.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace MathlibExt.Analysis.ODE

/-- Let `f` be continuous and strictly increasing on a real interval `S`. At `t ∈ S` suppose
`f` and `g` have derivatives `p ≠ 0` and `q` within `S`. On `f '' S`, the inverse of `f` and
`g` composed with that inverse have derivatives `1 / p` and `q / p` at `f t`, respectively.
No claim is made about the inverse outside `f '' S`.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, §3, equation (6); the interval formulation is derived here. -/
theorem hasDerivWithinAt_reparametrize {S : Set ℝ} [S.OrdConnected] {f g : ℝ → ℝ}
    {t p q : ℝ} (ht : t ∈ S) (hc : ContinuousOn f S) (hm : StrictMonoOn f S)
    (hf : HasDerivWithinAt f p S t) (hg : HasDerivWithinAt g q S t) (hp : p ≠ 0) :
    let T := Function.invFunOn f S
    HasDerivWithinAt T (1 / p) (f '' S) (f t) ∧
      HasDerivWithinAt (g ∘ T) (q / p) (f '' S) (f t) := by
  have : (f '' S).OrdConnected :=
    ((Set.OrdConnected.isPreconnected (s := S) inferInstance).image f hc).ordConnected
  have hbij := hm.injOn.bijOn_image
  have hmap := hbij.surjOn.mapsTo_invFunOn
  have hT := Real.hasDerivWithinAt_inverse_interval ht (Or.inl hm) hbij.mapsTo hmap
    hbij.invOn_invFunOn hf hp
  have hg' : HasDerivWithinAt g q S (Function.invFunOn f S (f t)) := by
    rwa [hm.injOn.leftInvOn_invFunOn ht]
  exact ⟨by simpa only [one_div] using hT, by
    simpa only [div_eq_mul_inv] using hg'.comp (f t) hT hmap⟩

/-- Let a real function `u` be continuous on `[c,∞)` and have derivative `d x` for `x > c`.
If `0 ≤ d x ≤ k x` for `x > c` and `k` is integrable on `[c,∞)`, then `u` has a finite limit at
infinity, between `u c` and `u c + ∫ x in (c,∞), k x`. In particular the inverse time along an
unbounded branch has a finite limit if its reciprocal velocity admits this integrable majorant.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Appendix A, proof of Theorem 5(ii); the derivative comparison is derived here. -/
theorem exists_tendsto_of_deriv_le_integrable {u d k : ℝ → ℝ} {c : ℝ}
    (hc : ContinuousOn u (Ici c)) (hd : ∀ x, c < x → HasDerivAt u (d x) x)
    (hdk : ∀ x, c < x → 0 ≤ d x ∧ d x ≤ k x) (hk : IntegrableOn k (Ici c)) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) ∧ u c ≤ L ∧ L ≤ u c + ∫ x in Ioi c, k x := by
  have hm : MonotoneOn u (Ici c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici c) hc
    · rw [interior_Ici]
      exact fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hd x hx).deriv]
      exact (hdk x hx).1
  have hb (x : ℝ) (hx : c ≤ x) : u x ≤ u c + ∫ z in Ioi c, k z := by
    have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hx
      (hc.mono Icc_subset_Ici_self) (fun y hy ↦ (hd y hy.1).hasDerivWithinAt)
      (hk.mono_set Icc_subset_Ici_self) (fun y hy ↦ (hdk y hy.1).2)
    rw [intervalIntegral.integral_of_le hx] at h
    have hbound : ∫ z in Ioc c x, k z ≤ ∫ z in Ioi c, k z :=
      setIntegral_mono_set (hk.mono_set Ioi_subset_Ici_self)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ (hdk y hy).1.trans (hdk y hy).2)
        (Filter.Eventually.of_forall fun _ hy ↦ hy.1)
    linarith
  let U (x : ℝ) := u (max c x)
  have hmU : Monotone U := fun _ _ h ↦ hm (le_max_left ..) (le_max_left ..) (max_le_max_left c h)
  have hupper (x : ℝ) : U x ≤ u c + ∫ z in Ioi c, k z := hb _ (le_max_left ..)
  have hlim := tendsto_atTop_ciSup hmU (show BddAbove (range U) from
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hupper x⟩)
  have h := hlim.congr' (show U =ᶠ[atTop] u from (eventually_ge_atTop c).mono
    fun x hx ↦ by simp only [U, max_eq_right hx])
  exact ⟨_, h, ge_of_tendsto h ((eventually_ge_atTop c).mono fun x hx ↦ hm le_rfl hx hx),
    le_of_tendsto h ((eventually_ge_atTop c).mono fun x hx ↦ hb x hx)⟩

/-- On `[s,t]`, suppose `s ≤ t`, a differentiable path `v` never falls below `v s`, and its
velocity is at least `q(v)` there. Suppose `q` is continuous, is positive at every `x ≥ v s`,
and `1/q` is integrable on `(v s,∞)`. Then `t - s ≤ ∫ x in (v s,∞), 1/q(x)`. In particular a
path satisfying these assumptions cannot persist for arbitrarily long times from the same start.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Appendix A, proof of Theorem 5(ii); integral comparison derived here. -/
theorem elapsed_le_integral_inv_speed {v d q : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hq : Continuous q)
    (hp : ∀ x, v s ≤ x → 0 < q x) (hi : IntegrableOn (fun x ↦ (q x)⁻¹) (Ioi (v s)))
    (hmin : ∀ x ∈ Icc s t, v s ≤ v x) (hv : ∀ x ∈ Icc s t, HasDerivAt v (d x) x)
    (hspeed : ∀ x ∈ Icc s t, q (v x) ≤ d x) : t - s ≤ ∫ z in Ioi (v s), (q z)⁻¹ := by
  let k (z : ℝ) := (q (max (v s) z))⁻¹
  have hk : Continuous k := (hq.comp (continuous_const.max continuous_id)).inv₀
    fun z ↦ (hp _ (le_max_left (v s) z)).ne'
  let H (u : ℝ) := ∫ z in v s..v u, k z
  have hD (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt H (k (v x) * d x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
      hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).comp x (hv x hx)
  have h := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
    (fun x hx ↦ (hD x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt) (C := 1)
    (fun x hx ↦ by
      have hm := hmin x (interior_subset hx)
      rw [(hD x (interior_subset hx)).deriv]
      simp only [k, max_eq_right hm, inv_mul_eq_div]
      exact (one_le_div (hp _ hm)).mpr (hspeed x (interior_subset hx)))
    s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
  have hst' := hmin t (right_mem_Icc.mpr hst)
  simp only [one_mul, H, intervalIntegral.integral_same, sub_zero,
    intervalIntegral.integral_of_le hst'] at h
  have heq : (∫ z in Ioc (v s) (v t), k z) = ∫ z in Ioc (v s) (v t), (q z)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by simp only [k, max_eq_right hz.1.le]
  rw [heq] at h
  exact h.trans (setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi
    fun z hz ↦ inv_nonneg.mpr (hp z hz.le).le) (Filter.Eventually.of_forall fun _ hz ↦ hz.1))

/-- Let `j` be a natural number. Suppose `F` is continuous, `F(x)-b x+k` is positive for
`x ≥ c`, and eventually `F(x) ≥ α x^p`, where `α > 0` and `j + 1 < p`. Then
`x^j / (F(x)-b x+k)` is integrable on `[c,∞)`. The affine perturbation need not be positive.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, assumptions (A1)–(A2); the weighted comparison is derived here. -/
theorem integrableOn_pow_div_affinePerturbation {F : ℝ → ℝ} {c b k α p : ℝ} (j : ℕ)
    (hF : Continuous F) (hpos : ∀ x, c ≤ x → 0 < F x - b * x + k) (hα : 0 < α)
    (hp : (j : ℝ) + 1 < p) (hg : ∀ᶠ x in atTop, α * x ^ p ≤ F x) :
    IntegrableOn (fun x ↦ x ^ j / (F x - b * x + k)) (Ici c) := by
  have hA : 0 < α / 2 := half_pos hα
  have he : 0 < p - 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hdom : ∀ᶠ x in atTop, α / 2 * x ^ p ≤ F x - b * x + k := by
    filter_upwards [hg, eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop he).eventually_ge_atTop ((|b| + |k|) / (α / 2))] with x hF' hx hpow
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hxp : x ^ p = x ^ (p - 1) * x := by
      simpa only [sub_add_cancel] using Real.rpow_add_one hx0.ne' (p - 1)
    rw [hxp] at hF' ⊢
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hA).mp hpow) hx0.le
    nlinarith only [hF', hm, mul_le_mul_of_nonneg_right (le_abs_self b) hx0.le,
      mul_le_mul_of_nonneg_left hx (abs_nonneg k), neg_le_abs k]
  have hc : ContinuousOn (fun x ↦ x ^ j / (F x - b * x + k)) (Ici c) :=
    (continuous_id.pow j).continuousOn.div
      ((hF.sub (continuous_const.mul continuous_id)).add continuous_const).continuousOn
      (fun x hx ↦ (hpos x hx).ne')
  apply integrableOn_Ici_iff_integrableAtFilter_atTop.mpr
  refine ⟨?_, hc.locallyIntegrableOn measurableSet_Ici⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hdom.and ((eventually_ge_atTop c).and
    (eventually_ge_atTop (1 : ℝ))))
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one (hR R le_rfl).2.2
  have hmaj : IntegrableOn (fun x : ℝ ↦ (α / 2)⁻¹ * x ^ ((j : ℝ) - p)) (Ioi R) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : (j : ℝ) - p < -1) hR₀).const_mul _
  refine ⟨Ioi R, Ioi_mem_atTop R, hmaj.mono_nonneg
    ((hc.mono (show Ioi R ⊆ Ici c from fun x hx ↦ (hR x hx.le).2.1)).aestronglyMeasurable
      measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ div_nonneg
      (pow_nonneg (hR₀.trans hx).le _) (hpos x (hR x hx.le).2.1).le) ?_⟩
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro x hx
  have hx0 := hR₀.trans hx
  have hinv := inv_anti₀ (mul_pos hA (Real.rpow_pos_of_pos hx0 p)) (hR x hx.le).1
  rw [mul_inv_rev] at hinv
  rw [Real.rpow_sub hx0, Real.rpow_natCast]
  simp only [div_eq_mul_inv]
  calc
    _ ≤ x ^ j * ((x ^ p)⁻¹ * (α / 2)⁻¹) := mul_le_mul_of_nonneg_left hinv (pow_nonneg hx0.le _)
    _ = _ := by ring

/-- Suppose `s < B` and `v` is continuous and strictly increasing on `[s,B)`, tending to
positive infinity on approach to `B` from the left. Its image is exactly `[v(s),∞)`, and the
inverse on that interval sends the filter at positive infinity to the entire left-neighborhood
filter of `B`. In particular inverse time tends to `B`, and composition with the inverse preserves
and reflects every limit of a second coordinate at the spike, including an infinite limit.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Theorem 2(ii); the filter identity is derived here. -/
theorem image_and_map_invFunOn_of_blowup {v : ℝ → ℝ} {s B : ℝ} (hs : s < B)
    (hc : ContinuousOn v (Ico s B)) (hm : StrictMonoOn v (Ico s B))
    (hv : Tendsto v (𝓝[<] B) atTop) : v '' Ico s B = Ici (v s) ∧
      Filter.map (Function.invFunOn v (Ico s B)) atTop = 𝓝[<] B := by
  let S := Ico s B
  let T := Function.invFunOn v S
  have hsS : s ∈ S := ⟨le_rfl, hs⟩
  have hsurj : v '' S = Ici (v s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hm.monotoneOn hsS hx hx.1
    · intro hy
      obtain ⟨r, hr, hyr⟩ := ((show ∀ᶠ r in 𝓝[<] B, r ∈ Ioo s B from Ioo_mem_nhdsLT hs).and
        (hv.eventually_ge_atTop y)).exists
      have hsub : Icc s r ⊆ S := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hr.2⟩
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc hr.1.le (hc.mono hsub) ⟨hy, hyr⟩
      exact ⟨x, hsub hx, he⟩
  have hIm (y : ℝ) (hy : v s ≤ y) : y ∈ v '' S := by rw [hsurj]; exact hy
  have hT (y : ℝ) (hy : v s ≤ y) : T y ∈ S ∧ v (T y) = y := Function.invFunOn_pos (hIm y hy)
  have hlt : ∀ᶠ y in atTop, T y < B := (eventually_ge_atTop (v s)).mono fun y hy ↦ (hT y hy).1.2
  have hlim : Tendsto T atTop (𝓝[<] B) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, hlt⟩
    · intro r hr
      obtain ⟨u, hu, huB⟩ := exists_between (max_lt hr hs)
      have huS : u ∈ S := ⟨(lt_of_le_of_lt (le_max_right r s) hu).le, huB⟩
      filter_upwards [eventually_ge_atTop (v s), eventually_ge_atTop (v u)] with y hy huy
      have hle := (hm.le_iff_le huS (hT y hy).1).mp ((hT y hy).2.symm ▸ huy)
      exact lt_of_lt_of_le ((le_max_left r s).trans_lt hu) hle
    · exact fun r hr ↦ hlt.mono fun _ hy ↦ hy.trans hr
  refine ⟨hsurj, le_antisymm hlim ?_⟩
  have heq : T ∘ v =ᶠ[𝓝[<] B] id := (show ∀ᶠ t in 𝓝[<] B, t ∈ Ioo s B from
    Ioo_mem_nhdsLT hs).mono fun t ht ↦ hm.injOn.leftInvOn_invFunOn ⟨ht.1.le, ht.2⟩
  calc
    𝓝[<] B = Filter.map (T ∘ v) (𝓝[<] B) := by rw [Filter.map_congr heq, Filter.map_id]
    _ = Filter.map T (Filter.map v (𝓝[<] B)) := Filter.map_map.symm
    _ ≤ Filter.map T atTop := Filter.map_mono hv

end MathlibExt.Analysis.ODE
