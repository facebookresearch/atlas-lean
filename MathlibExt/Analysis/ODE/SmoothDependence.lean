/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.VariationalEquation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.ODE.Gronwall

/-!
# Smooth dependence on initial data

Let `V` be a vector field on an open subset `U` of a finite-dimensional real normed space `E`, let
`J` be an open interval containing `t₀`, let `U₀ ⊆ E` be open, and let `θ : ℝ × E → E` be a family
of solutions: for each `x ∈ U₀`, the curve `t ↦ θ (t, x)` is an integral curve of `V` on `J` that
starts at `x` at time `t₀` and stays in `U`. This file proves that for `n ∈ ℕ∞` with `n ≥ 1`, if `V`
is `Cⁿ` then `θ` is `Cⁿ`, and identifies the derivative of `θ` in the initial point with the
solution operator of the variational equation, built in
`MathlibExt.Analysis.ODE.VariationalEquation`. Continuous dependence needs more than continuity of
`V`, since solutions need not be unique; for locally Lipschitz `V` it is
`ODE.continuousOn_solutions_of_locallyLipschitzOn` in that file.

## Main results

* `ODE.hasFDerivAt_solutions_initial`: for a `C¹` field, `y ↦ θ (t, y)` has derivative `W (t, x)` at
  `x`, where `W = ODE.linearSolutionOperator A t₀` with `A (s, y) = DV (θ (s, y))`; that is,
  the derivative in the initial point solves `w' = DV (θ (s, x)) w`, `w (t₀) = id`.
* `ODE.hasDerivAt_fderiv_solutions_apply`: the same statement in terms of `fderiv`: for each
  `v`, `s ↦ D_x θ (s, x) v` has derivative `DV (θ (s, x)) (D_x θ (s, x) v)`.
* `ODE.hasFDerivAt_solutions`: `θ` is jointly differentiable on `J ×ˢ U₀`, with derivative
  `(τ, v) ↦ τ • V (θ (t, x)) + W (t, x) v`; `ODE.continuousOn_linearSolutionOperator_solutions`
  gives continuity of `W` there, and `ODE.contDiffOn_one_solutions` that `θ` is `C¹`.
* `ODE.contDiffOn_solutions`: for `n ∈ ℕ∞` with `n ≥ 1`, if `V` is `Cⁿ` then `θ` is `Cⁿ` on
  `J ×ˢ U₀`. The induction applies the `C¹` case to the system satisfied by the pair formed by a
  solution and its derivative in the initial point.

The arguments follow the proof of Lee's Theorem D.5. The first-order estimate behind
`ODE.hasFDerivAt_solutions_initial` combines a uniform expansion of `V` on a compact set (a
separate lemma) with a two-sided Grönwall inequality (another lemma, built on Mathlib's), and the
derivative is the solution operator `ODE.linearSolutionOperator` of
`MathlibExt.Analysis.ODE.VariationalEquation`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorem D.5 (the case
  `k ≥ 1`; continuous dependence for locally Lipschitz fields is
  `ODE.continuousOn_solutions_of_locallyLipschitzOn` in
  `MathlibExt.Analysis.ODE.VariationalEquation`).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Metric Filter Asymptotics
open scoped NNReal Topology


namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C¹` map on an open set has a first-order expansion that is uniform over a compact subset:
for every `ε > 0` there is `δ > 0` with `‖V q - V p - DV p (q - p)‖ ≤ ε ‖q - p‖` whenever `p ∈ C`
and `‖q - p‖ ≤ δ`. -/
private lemma exists_uniform_remainder [FiniteDimensional ℝ E] {U C : Set E} {V : E → E}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hC : IsCompact C) (hCU : C ⊆ U) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ C, ∀ q, ‖q - p‖ ≤ δ → ‖V q - V p - fderiv ℝ V p (q - p)‖ ≤ ε * ‖q - p‖ := by
  obtain ⟨ρ, hρ, hρU⟩ := hC.exists_cthickening_subset_open hU hCU
  have hK : IsCompact (cthickening ρ C) := hC.cthickening
  have hcont : ContinuousOn (fderiv ℝ V) (cthickening ρ C) :=
    (hV.continuousOn_fderiv_of_isOpen hU le_rfl).mono hρU
  obtain ⟨δ', hδ', hunif⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hcont) ε hε
  refine ⟨min ρ (δ' / 2), lt_min hρ (half_pos hδ'), fun p hp q hq ↦ ?_⟩
  have hball : closedBall p (min ρ (δ' / 2)) ⊆ cthickening ρ C :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (closedBall_subset_cthickening hp ρ)
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fderiv ℝ V)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (convex_closedBall p _) (mem_closedBall_self (le_trans (norm_nonneg _) hq))
    (mem_closedBall_iff_norm.mpr hq)
  · have hzU : z ∈ U := hρU (hball hz)
    exact ((hV.differentiableOn one_ne_zero z hzU).differentiableAt
      (hU.mem_nhds hzU)).hasFDerivAt.hasFDerivWithinAt
  · have hzp : dist z p < δ' := (mem_closedBall.mp hz).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hδ'))
    rw [← dist_eq_norm]
    exact (hunif z (hball hz) p (hball (mem_closedBall_self
      (le_trans (norm_nonneg _) hq))) hzp).le

/-- A two-sided Grönwall estimate from a zero initial value: if `e` is differentiable on `(a, b)`,
`t₀ ∈ (a, b)`, `e t₀ = 0` and `‖e'‖ ≤ K ‖e‖ + η` on `(a, b)` with `K > 0`, then
`‖e s‖ ≤ η / K * (exp (K |s - t₀|) - 1)` on `(a, b)`. -/
private lemma norm_le_of_norm_deriv_le {e e' : ℝ → E} {a b t₀ K η : ℝ} (hK : 0 < K)
    (ht₀ : t₀ ∈ Ioo a b) (he : ∀ s ∈ Ioo a b, HasDerivAt e (e' s) s) (he₀ : e t₀ = 0)
    (hbound : ∀ s ∈ Ioo a b, ‖e' s‖ ≤ K * ‖e s‖ + η) :
    ∀ s ∈ Ioo a b, ‖e s‖ ≤ η / K * (Real.exp (K * |s - t₀|) - 1) := by
  intro s hs
  rcases le_total t₀ s with hts | hst
  · have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (f' := e') (δ := 0)
      (K := K) (ε := η) (a := t₀) (b := s)
      (fun u hu ↦ (he u ⟨ht₀.1.trans_le hu.1, hu.2.trans_lt hs.2⟩).continuousAt.continuousWithinAt)
      (fun u hu ↦ (he u ⟨ht₀.1.trans_le hu.1, hu.2.trans hs.2⟩).hasDerivWithinAt)
      (by simp [he₀]) (fun u hu ↦ hbound u ⟨ht₀.1.trans_le hu.1, hu.2.trans hs.2⟩) s ⟨hts, le_rfl⟩
    rw [gronwallBound_of_K_ne_0 hK.ne'] at h
    simpa [abs_of_nonneg (sub_nonneg.mpr hts)] using h
  · -- reverse time: `f u = e (-u)` on `[-t₀, -s]`
    have hmem : ∀ u ∈ Icc (-t₀) (-s), -u ∈ Ioo a b := fun u hu ↦
      ⟨hs.1.trans_le (le_neg.mpr hu.2), (neg_le.mpr hu.1).trans_lt ht₀.2⟩
    have hderiv : ∀ u ∈ Icc (-t₀) (-s), HasDerivAt (fun u ↦ e (-u)) (-e' (-u)) u := fun u hu ↦ by
      have := (he (-u) (hmem u hu)).scomp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using this
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun u ↦ e (-u))
      (f' := fun u ↦ -e' (-u)) (δ := 0) (K := K) (ε := η) (a := -t₀) (b := -s)
      (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (by simp [he₀]) (fun u hu ↦ by
        simpa using hbound (-u) (hmem u (Ico_subset_Icc_self hu))) (-s)
      ⟨neg_le_neg hst, le_rfl⟩
    rw [gronwallBound_of_K_ne_0 hK.ne'] at h
    simpa [abs_of_nonpos (sub_nonpos.mpr hst), neg_add_eq_sub] using h

section Differentiable

variable [FiniteDimensional ℝ E] {U U₀ : Set E} {J : Set ℝ} {V : E → E} {θ : ℝ × E → E} {t₀ : ℝ}

/-- **Differentiability in the initial point.** Let `V` be `C¹` on an open subset `U` of a
finite-dimensional real normed space `E`, let `J` be an open interval containing `t₀`, let `U₀ ⊆ E`
be open, and let `θ : ℝ × E → E` map `J ×ˢ U₀` into `U`, where for every `x ∈ U₀` the curve
`t ↦ θ (t, x)` is an integral curve of `V` on `J` with `θ (t₀, x) = x`. Then for `t ∈ J` and
`x ∈ U₀`, the map `y ↦ θ (t, y)` has derivative `W (t, x)` at `x`, where
`W = linearSolutionOperator A t₀` is the solution operator of the variational equation
`w' = DV (θ (s, x)) w`, `w (t₀) = id`, with `A (s, y) = fderiv ℝ V (θ (s, y))`. -/
theorem hasFDerivAt_solutions_initial (hU : IsOpen U) (hU₀ : IsOpen U₀) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (hV : ContDiffOn ℝ 1 V U) (hmaps : MapsTo θ (J ×ˢ U₀) U)
    (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J)
    {t : ℝ} {x : E} (ht : t ∈ J) (hx : x ∈ U₀) :
    HasFDerivAt (fun y ↦ θ (t, y))
      (linearSolutionOperator (fun q ↦ fderiv ℝ V (θ q)) t₀ (t, x)) x := by
  set A : ℝ × E → E →L[ℝ] E := fun q ↦ fderiv ℝ V (θ q)
  obtain ⟨a, b, r, C, L, hab, ht₀ab, htab, hr, hC, hCU, hmapsC, hL⟩ :=
    exists_box_lipschitzOnWith_solutions hU hJ hJc (hV.locallyLipschitzOn_of_isOpen hU) hmaps
      hθ₀ hθ ht₀ ht hx
  obtain ⟨r', hr', hr'U₀⟩ := Metric.isOpen_iff.mp hU₀ x hx
  have hθc := continuousOn_solutions_of_contDiffOn hU hJ hJc hV hmaps hθ₀ hθ ht₀
  have hDV : ContinuousOn (fderiv ℝ V) U := hV.continuousOn_fderiv_of_isOpen hU le_rfl
  have hAx : ContinuousOn (fun s ↦ A (s, x)) (Icc a b) :=
    hDV.comp (hθc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hab hs, hx⟩)
      fun s hs ↦ hmaps ⟨hab hs, hx⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hAx
  set K := max M 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hAK : ∀ s ∈ Icc a b, ‖A (s, x)‖ ≤ K := fun s hs ↦ (hM s hs).trans (le_max_left _ _)
  set W := linearSolutionOperator A t₀
  set G := (Real.exp (K * (b - a)) - 1) / K
  have hba : 0 ≤ b - a := by linarith [htab.1, htab.2]
  have hG : 0 ≤ G :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK.le hba))) hK.le
  have hL0 : (0 : ℝ) ≤ L := L.2
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  set ε := c / ((L + 1) * (G + 1))
  have hε : 0 < ε := div_pos hc (mul_pos (by positivity) (by positivity))
  obtain ⟨δ, hδ, hrem⟩ := exists_uniform_remainder hU hV hC hCU hε
  have hρ : 0 < min (min r r') (δ / (L + 1)) :=
    lt_min (lt_min hr hr') (div_pos hδ (by positivity))
  filter_upwards [ball_mem_nhds x hρ] with y hy
  have hyx : dist y x < min (min r r') (δ / (L + 1)) := hy
  have hyS : y ∈ closedBall x r ∩ U₀ :=
    ⟨hyx.le.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hr'U₀ (hyx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩
  have hxS : x ∈ closedBall x r ∩ U₀ := ⟨mem_closedBall_self hr.le, hx⟩
  have hLy : L * ‖y - x‖ ≤ δ := by
    rw [← dist_eq_norm]
    calc (L : ℝ) * dist y x ≤ L * (δ / (L + 1)) :=
          mul_le_mul_of_nonneg_left (hyx.le.trans (min_le_right _ _)) hL0
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  set e : ℝ → E := fun s ↦ θ (s, y) - θ (s, x) - W (s, x) (y - x)
  set e' : ℝ → E := fun s ↦ V (θ (s, y)) - V (θ (s, x)) - A (s, x) (W (s, x) (y - x))
  have he : ∀ s ∈ Ioo a b, HasDerivAt e (e' s) s := fun s hs ↦ by
    have hsJ : s ∈ J := hab (Ioo_subset_Icc_self hs)
    exact (((hθ y hyS.2 s hsJ).hasDerivAt (hJ.mem_nhds hsJ)).sub
      ((hθ x hx s hsJ).hasDerivAt (hJ.mem_nhds hsJ))).sub
      (hasDerivAt_linearSolutionOperator_apply (Ioo_subset_Icc_self ht₀ab) hs hAx (y - x))
  have he₀ : e t₀ = 0 := by simp [e, W, hθ₀ y hyS.2, hθ₀ x hx]
  have hbound : ∀ s ∈ Ioo a b, ‖e' s‖ ≤ K * ‖e s‖ + ε * L * ‖y - x‖ := fun s hs ↦ by
    have hs' := Ioo_subset_Icc_self hs
    have hdist : ‖θ (s, y) - θ (s, x)‖ ≤ L * ‖y - x‖ := by
      simpa [dist_eq_norm] using (hL s hs').dist_le_mul y hyS x hxS
    have hR := hrem (θ (s, x)) (hmapsC ⟨hs', hxS⟩) (θ (s, y)) (hdist.trans hLy)
    have heq : e' s = A (s, x) (e s) +
        (V (θ (s, y)) - V (θ (s, x)) - A (s, x) (θ (s, y) - θ (s, x))) := by
      simp only [e', e, map_sub]
      abel
    rw [heq]
    calc ‖A (s, x) (e s) + (V (θ (s, y)) - V (θ (s, x)) - A (s, x) (θ (s, y) - θ (s, x)))‖
        ≤ ‖A (s, x)‖ * ‖e s‖ + ε * ‖θ (s, y) - θ (s, x)‖ :=
          (norm_add_le _ _).trans (add_le_add ((A (s, x)).le_opNorm _) hR)
      _ ≤ K * ‖e s‖ + ε * (L * ‖y - x‖) :=
          add_le_add (mul_le_mul_of_nonneg_right (hAK s hs') (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hdist hε.le)
      _ = K * ‖e s‖ + ε * L * ‖y - x‖ := by ring
  have h := norm_le_of_norm_deriv_le hK ht₀ab he he₀ hbound t htab
  have hexp : Real.exp (K * |t - t₀|) ≤ Real.exp (K * (b - a)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK.le)
    rw [abs_le]
    constructor <;> linarith [htab.1, htab.2, ht₀ab.1, ht₀ab.2]
  have hy0 : 0 ≤ ε * L * ‖y - x‖ := by positivity
  calc ‖e t‖ ≤ ε * L * ‖y - x‖ / K * (Real.exp (K * |t - t₀|) - 1) := h
    _ ≤ ε * L * ‖y - x‖ / K * (Real.exp (K * (b - a)) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hy0 hK.le)
    _ = ε * L * G * ‖y - x‖ := by simp only [G]; ring
    _ ≤ ε * ((L + 1) * (G + 1)) * ‖y - x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        nlinarith [mul_nonneg hε.le hL0, mul_nonneg hε.le hG, mul_nonneg (mul_nonneg hε.le hL0) hG]
    _ = c * ‖y - x‖ := by
        simp only [ε]
        rw [div_mul_cancel₀ _ (by positivity)]

/-- Under the field, interval and solution-family hypotheses of `ODE.hasFDerivAt_solutions_initial`
(`V` of class `C¹` on `U`, and for `x ∈ U₀` the curve `t ↦ θ (t, x)` an integral curve of `V` on `J`
with `θ (t₀, x) = x`), set `A q = fderiv ℝ V (θ q)`. Then the solution operator
`ODE.linearSolutionOperator A t₀` of the variational equation is jointly continuous on `J ×ˢ U₀`. -/
theorem continuousOn_linearSolutionOperator_solutions (hU : IsOpen U) (hU₀ : IsOpen U₀)
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hV : ContDiffOn ℝ 1 V U)
    (hmaps : MapsTo θ (J ×ˢ U₀) U) (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J) :
    ContinuousOn (linearSolutionOperator (fun q ↦ fderiv ℝ V (θ q)) t₀) (J ×ˢ U₀) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨a, b, r, -, -, hab, ht₀ab, htab, hr, -⟩ :=
    exists_box_lipschitzOnWith_solutions hU hJ hJc (hV.locallyLipschitzOn_of_isOpen hU) hmaps
      hθ₀ hθ ht₀ ht hx
  have hθc := continuousOn_solutions_of_contDiffOn hU hJ hJc hV hmaps hθ₀ hθ ht₀
  have hsub : Icc a b ×ˢ (closedBall x r ∩ U₀) ⊆ J ×ˢ U₀ := prod_mono hab inter_subset_right
  have hA : ContinuousOn (fun q ↦ fderiv ℝ V (θ q)) (Icc a b ×ˢ (closedBall x r ∩ U₀)) :=
    (hV.continuousOn_fderiv_of_isOpen hU le_rfl).comp (hθc.mono hsub) (hmaps.mono_left hsub)
  have hnhds : Icc a b ×ˢ (closedBall x r ∩ U₀) ∈ 𝓝 (t, x) :=
    prod_mem_nhds (Icc_mem_nhds htab.1 htab.2)
      (inter_mem (closedBall_mem_nhds x hr) (hU₀.mem_nhds hx))
  exact ((continuousOn_linearSolutionOperator (Ioo_subset_Icc_self ht₀ab) hA).continuousAt
    hnhds).continuousWithinAt

/-- **Joint differentiability of the solutions.** Under the hypotheses of
`ODE.hasFDerivAt_solutions_initial`, `θ` is differentiable at every `(t, x) ∈ J ×ˢ U₀`, with
derivative `(τ, v) ↦ τ • V (θ (t, x)) + W (t, x) v`, where `W` is the solution operator of the
variational equation along `θ (·, x)`. -/
theorem hasFDerivAt_solutions (hU : IsOpen U) (hU₀ : IsOpen U₀) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (hV : ContDiffOn ℝ 1 V U) (hmaps : MapsTo θ (J ×ˢ U₀) U)
    (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J)
    {t : ℝ} {x : E} (ht : t ∈ J) (hx : x ∈ U₀) :
    HasFDerivAt θ (((1 : ℝ →L[ℝ] ℝ).smulRight (V (θ (t, x)))).coprod
      (linearSolutionOperator (fun q ↦ fderiv ℝ V (θ q)) t₀ (t, x))) (t, x) := by
  have hnhds : J ×ˢ U₀ ∈ 𝓝 (t, x) := (hJ.prod hU₀).mem_nhds ⟨ht, hx⟩
  have hθc := continuousOn_solutions_of_contDiffOn hU hJ hJc hV hmaps hθ₀ hθ ht₀
  have hsr : Continuous fun v : E ↦ (1 : ℝ →L[ℝ] ℝ).smulRight v :=
    (ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)).continuous
  have hVθ : ContinuousAt (fun q ↦ V (θ q)) (t, x) :=
    (hV.continuousOn.continuousAt (hU.mem_nhds (hmaps ⟨ht, hx⟩))).comp
      (hθc.continuousAt hnhds)
  refine (hasStrictFDerivAt_uncurry_coprod (f := fun t y ↦ θ (t, y))
    (f₁ := fun t y ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (V (θ (t, y))))
    (f₂ := fun t y ↦ linearSolutionOperator (fun q ↦ fderiv ℝ V (θ q)) t₀ (t, y)) ?_ ?_
    (hsr.continuousAt.comp hVθ) ?_).hasFDerivAt
  · filter_upwards [hnhds] with q hq
    exact ((hθ q.2 hq.2 q.1 hq.1).hasDerivAt (hJ.mem_nhds hq.1)).hasFDerivAt
  · filter_upwards [hnhds] with q hq
    exact hasFDerivAt_solutions_initial hU hU₀ hJ hJc hV hmaps hθ₀ hθ ht₀ hq.1 hq.2
  · exact (continuousOn_linearSolutionOperator_solutions hU hU₀ hJ hJc hV hmaps hθ₀ hθ
      ht₀).continuousAt hnhds

/-- Let `E` be a finite-dimensional real normed space, let `U, U₀ ⊆ E` be open, let `J ⊆ ℝ` be
open and order-connected with `t₀ ∈ J`, let `V` be `C¹` on `U`, and let `θ` map `J ×ˢ U₀` into
`U`, where for each `x ∈ U₀` the curve `t ↦ θ (t, x)` is an integral curve of `V` on `J` with
`θ (t₀, x) = x`. Let `n : ℕ`. If `q ↦ V (θ q)` and the solution operator
`ODE.linearSolutionOperator A t₀` of the variational equation, with `A q = fderiv ℝ V (θ q)`, are
`Cⁿ` on `J ×ˢ U₀`, then `θ` is `Cⁿ⁺¹` on `J ×ˢ U₀`. -/
private lemma contDiffOn_succ_solutions_of_contDiffOn (n : ℕ) (hU : IsOpen U) (hU₀ : IsOpen U₀)
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hV : ContDiffOn ℝ 1 V U)
    (hmaps : MapsTo θ (J ×ˢ U₀) U) (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J)
    (hVθ : ContDiffOn ℝ n (fun q ↦ V (θ q)) (J ×ˢ U₀))
    (hW : ContDiffOn ℝ n (linearSolutionOperator (fun q ↦ fderiv ℝ V (θ q)) t₀) (J ×ˢ U₀)) :
    ContDiffOn ℝ (n + 1 : ℕ) θ (J ×ˢ U₀) := by
  have hD := fun q (hq : q ∈ J ×ˢ U₀) ↦
    hasFDerivAt_solutions hU hU₀ hJ hJc hV hmaps hθ₀ hθ ht₀ hq.1 hq.2
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (hJ.prod hU₀)]
  refine ⟨fun q hq ↦ (hD q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr (f := fun q ↦ ((1 : ℝ →L[ℝ] ℝ).smulRight (V (θ q))).coprod
    (linearSolutionOperator (fun q ↦ fderiv ℝ V (θ q)) t₀ q)) ?_ fun q hq ↦ (hD q hq).fderiv
  have h1 : ContDiffOn ℝ n (fun q ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (V (θ q))) (J ×ˢ U₀) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn hVθ
  exact (ContinuousLinearMap.coprodEquivL (S := ℝ)).contDiff.comp_contDiffOn (h1.prodMk hW)

/-- **The solutions are `C¹`.** Under the hypotheses of `ODE.hasFDerivAt_solutions_initial`, `θ` is
`C¹` on `J ×ˢ U₀`. -/
theorem contDiffOn_one_solutions (hU : IsOpen U) (hU₀ : IsOpen U₀) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (hV : ContDiffOn ℝ 1 V U) (hmaps : MapsTo θ (J ×ˢ U₀) U)
    (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J) :
    ContDiffOn ℝ 1 θ (J ×ˢ U₀) := by
  have hθc := continuousOn_solutions_of_contDiffOn hU hJ hJc hV hmaps hθ₀ hθ ht₀
  simpa using contDiffOn_succ_solutions_of_contDiffOn 0 hU hU₀ hJ hJc hV hmaps hθ₀ hθ ht₀
    (contDiffOn_zero.mpr (hV.continuousOn.comp hθc hmaps))
    (contDiffOn_zero.mpr
      (continuousOn_linearSolutionOperator_solutions hU hU₀ hJ hJc hV hmaps hθ₀ hθ ht₀))

/-- **The derivative solves the variational equation.** Under the hypotheses of
`ODE.hasFDerivAt_solutions_initial`, for `t ∈ J`, `x ∈ U₀` and `v : E`, the curve
`s ↦ D_x θ (s, x) v` has derivative `DV (θ (t, x)) (D_x θ (t, x) v)` at `t`, where
`D_x θ (s, x) = fderiv ℝ (fun y ↦ θ (s, y)) x`. -/
theorem hasDerivAt_fderiv_solutions_apply (hU : IsOpen U) (hU₀ : IsOpen U₀) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (hV : ContDiffOn ℝ 1 V U) (hmaps : MapsTo θ (J ×ˢ U₀) U)
    (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J)
    {t : ℝ} {x : E} (ht : t ∈ J) (hx : x ∈ U₀) (v : E) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun y ↦ θ (s, y)) x v)
      (fderiv ℝ V (θ (t, x)) (fderiv ℝ (fun y ↦ θ (t, y)) x v)) t := by
  obtain ⟨a, b, -, -, -, hab, ht₀ab, htab, -⟩ :=
    exists_box_lipschitzOnWith_solutions hU hJ hJc (hV.locallyLipschitzOn_of_isOpen hU) hmaps
      hθ₀ hθ ht₀ ht hx
  have hθc := continuousOn_solutions_of_contDiffOn hU hJ hJc hV hmaps hθ₀ hθ ht₀
  have hAx : ContinuousOn (fun s ↦ fderiv ℝ V (θ (s, x))) (Icc a b) :=
    (hV.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (hθc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hab hs, hx⟩)
      fun s hs ↦ hmaps ⟨hab hs, hx⟩
  have hW := hasDerivAt_linearSolutionOperator_apply (A := fun q ↦ fderiv ℝ V (θ q))
    (Ioo_subset_Icc_self ht₀ab) htab hAx v
  rw [(hasFDerivAt_solutions_initial hU hU₀ hJ hJc hV hmaps hθ₀ hθ ht₀ ht hx).fderiv]
  refine hW.congr_of_eventuallyEq ?_
  filter_upwards [hJ.mem_nhds ht] with s hs
  rw [(hasFDerivAt_solutions_initial hU hU₀ hJ hJc hV hmaps hθ₀ hθ ht₀ hs hx).fderiv]

end Differentiable

section Smooth

universe u

/-- The induction behind `ODE.contDiffOn_solutions`: a `C^(k+1)` field has `C^(k+1)` solutions.
The step applies the induction hypothesis to the system satisfied by the pair formed by a
solution and its derivative in the initial point. -/
private theorem contDiffOn_nat_succ_solutions (k : ℕ) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U U₀ : Set E} {J : Set ℝ} {V : E → E}
    {θ : ℝ × E → E} {t₀ : ℝ} (hU : IsOpen U) (hU₀ : IsOpen U₀) (hJ : IsOpen J)
    (hJc : J.OrdConnected) (hV : ContDiffOn ℝ (k + 1 : ℕ) V U) (hmaps : MapsTo θ (J ×ˢ U₀) U)
    (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J) :
    ContDiffOn ℝ (k + 1 : ℕ) θ (J ×ˢ U₀) := by
  induction k generalizing E with
  | zero => simpa using contDiffOn_one_solutions hU hU₀ hJ hJc (by simpa using hV) hmaps hθ₀ hθ ht₀
  | succ k ih =>
    have hV1 : ContDiffOn ℝ 1 V U := hV.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))
    have hθk : ContDiffOn ℝ (k + 1 : ℕ) θ (J ×ˢ U₀) :=
      ih hU hU₀ (hV.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))) hmaps hθ₀ hθ
    have hθc := continuousOn_solutions_of_contDiffOn hU hJ hJc hV1 hmaps hθ₀ hθ ht₀
    set A : ℝ × E → E →L[ℝ] E := fun q ↦ fderiv ℝ V (θ q)
    set W := linearSolutionOperator A t₀
    -- the system satisfied by a solution and its derivative in the initial point
    set F : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) := fun p ↦ (V p.1, (fderiv ℝ V p.1).comp p.2)
    set Θ : ℝ × (E × (E →L[ℝ] E)) → E × (E →L[ℝ] E) :=
      fun q ↦ (θ (q.1, q.2.1), (W (q.1, q.2.1)).comp q.2.2)
    have hF : ContDiffOn ℝ (k + 1 : ℕ) F (U ×ˢ univ) :=
      ((hV.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))).comp
        (contDiffOn_fst (s := U ×ˢ univ)) fun p hp ↦ hp.1).prodMk
        (((hV.fderiv_of_isOpen hU (by push_cast; exact le_rfl)).comp
          (contDiffOn_fst (s := U ×ˢ univ)) fun p hp ↦ hp.1).clm_comp contDiffOn_snd)
    have hW : ∀ y ∈ U₀, ∀ s ∈ J, HasDerivAt (fun s ↦ W (s, y)) ((A (s, y)).comp (W (s, y))) s := by
      intro y hy s hs
      obtain ⟨a, b, -, -, -, hab, ht₀ab, hsab, -⟩ :=
        exists_box_lipschitzOnWith_solutions hU hJ hJc (hV1.locallyLipschitzOn_of_isOpen hU)
          hmaps hθ₀ hθ ht₀ hs hy
      have hAy : ContinuousOn (fun s ↦ A (s, y)) (Icc a b) :=
        (hV1.continuousOn_fderiv_of_isOpen hU le_rfl).comp
          (hθc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hab hs, hy⟩)
          fun s hs ↦ hmaps ⟨hab hs, hy⟩
      exact hasDerivAt_linearSolutionOperator (Ioo_subset_Icc_self ht₀ab) hsab hAy
    have hΘ : ContDiffOn ℝ (k + 1 : ℕ) Θ (J ×ˢ (U₀ ×ˢ univ)) := by
      refine ih (hU.prod isOpen_univ) (hU₀.prod isOpen_univ) hF
        (fun q hq ↦ ⟨hmaps ⟨hq.1, hq.2.1⟩, mem_univ _⟩) (fun p hp ↦ ?_) (fun p hp s hs ↦ ?_)
      · simp [Θ, W, hθ₀ p.1 hp.1]
      · have hd := ((hθ p.1 hp.1 s hs).hasDerivAt (hJ.mem_nhds hs)).prodMk
          ((hW p.1 hp.1 s hs).clm_comp (hasDerivAt_const s p.2))
        refine (hd.congr_deriv ?_).hasDerivWithinAt
        ext1
        · rfl
        · simp [F, Θ, A, ContinuousLinearMap.comp_assoc]
    have hVθ : ContDiffOn ℝ (k + 1 : ℕ) (fun q ↦ V (θ q)) (J ×ˢ U₀) :=
      (hV.of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))).comp hθk hmaps
    have h2 : ContDiffOn ℝ (k + 1 : ℕ) W (J ×ˢ U₀) := by
      have hι : ContDiffOn ℝ (k + 1 : ℕ)
          (fun q : ℝ × E ↦ (q.1, (q.2, ContinuousLinearMap.id ℝ E))) (J ×ˢ U₀) :=
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      refine (contDiff_snd.comp_contDiffOn (hΘ.comp hι fun q hq ↦ ⟨hq.1, hq.2, mem_univ _⟩)).congr
        fun q _ ↦ ?_
      simp [Θ]
    exact contDiffOn_succ_solutions_of_contDiffOn (k + 1) hU hU₀ hJ hJc hV1 hmaps hθ₀ hθ ht₀ hVθ h2

variable [FiniteDimensional ℝ E] {U U₀ : Set E} {J : Set ℝ} {V : E → E} {θ : ℝ × E → E} {t₀ : ℝ}

/-- **Smooth dependence on initial data.** Let `n ∈ ℕ∞` with `n ≥ 1`, let `V` be `Cⁿ` on an open
subset `U` of a finite-dimensional real normed space `E`, let `J` be an open interval containing
`t₀`, let `U₀ ⊆ E` be open, and let `θ : ℝ × E → E` map `J ×ˢ U₀` into `U`, where for every
`x ∈ U₀` the curve `t ↦ θ (t, x)` is an integral curve of `V` on `J` with `θ (t₀, x) = x`. Then
`θ` is `Cⁿ` on `J ×ˢ U₀`. -/
theorem contDiffOn_solutions {n : ℕ∞} (hn : 1 ≤ n) (hU : IsOpen U) (hU₀ : IsOpen U₀)
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hV : ContDiffOn ℝ n V U)
    (hmaps : MapsTo θ (J ×ˢ U₀) U) (hθ₀ : ∀ x ∈ U₀, θ (t₀, x) = x)
    (hθ : ∀ x ∈ U₀, IsIntegralCurveOn (fun t ↦ θ (t, x)) (fun _ ↦ V) J) (ht₀ : t₀ ∈ J) :
    ContDiffOn ℝ n θ (J ×ˢ U₀) := by
  induction n using ENat.recTopCoe with
  | top =>
    refine contDiffOn_infty.mpr fun m ↦ ?_
    exact (contDiffOn_nat_succ_solutions m hU hU₀ hJ hJc (hV.of_le (by exact_mod_cast le_top))
      hmaps hθ₀ hθ ht₀).of_le (by exact_mod_cast Nat.le_succ m)
  | coe m =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by
      have : 1 ≤ m := by exact_mod_cast hn
      omega⟩
    exact contDiffOn_nat_succ_solutions k hU hU₀ hJ hJc hV hmaps hθ₀ hθ ht₀

end Smooth

end ODE
