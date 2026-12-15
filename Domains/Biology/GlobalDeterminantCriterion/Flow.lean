/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.GlobalDeterminantCriterion.Coordinates
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Trajectories of an admissible reaction system

Trajectories of an admissible reaction system keep the conservation laws `W x` and stay in the
nonnegative orthant, and two trajectories from the same point agree.

## References

* [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
  multistationarity* (Supporting Information, §3.1, (22) and (23))][conradi2017multistationarity]:
  under condition (22) on the
  rates the nonnegative orthant is forward invariant, which the source cites from another work.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

namespace WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

variable {n ℓ d : ℕ} {G : ReactionSystem n ℓ}

/-- A `C¹` map between finite-dimensional real normed spaces is Lipschitz on each closed ball. -/
theorem exists_lipschitzOnWith_closedBall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ 1 g) (x : E) (r : ℝ) : ∃ L, LipschitzOnWith L g (closedBall x r) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨Real.toNNReal C, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y _ => hg.differentiable one_ne_zero y) (fun y hy => ?_) (convex_closedBall x r)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  exact (hC y hy).trans (le_max_left _ _)

/-- **Quasi-positivity.** For an admissible system, at a nonnegative point with `x i = 0` the
`i`-th coordinate of `f(x)` is nonnegative. -/
theorem ReactionSystem.f_nonneg_of_eq_zero (hG : G.Admissible) {x : Fin n → ℝ}
    (hx : ∀ k, 0 ≤ x k) {i : Fin n} (hi : x i = 0) : 0 ≤ G.f x i := by
  simp only [ReactionSystem.f, Matrix.mulVec, dotProduct, ReactionSystem.N]
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hα : 0 < G.α i j
  · rw [hG.2.2 x hx j i hi hα, mul_zero]
  · rw [Nat.eq_zero_of_not_pos hα, Nat.cast_zero, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hG.2.1 x hx j)

theorem ReactionSystem.IsTrajectory.continuousAt {x₀ : Fin n → ℝ} {y : ℝ → Fin n → ℝ}
    (hy : G.IsTrajectory x₀ y) {t : ℝ} (ht : 0 ≤ t) : ContinuousAt y t :=
  (hy.2 t ht).continuousAt

theorem ReactionSystem.IsTrajectory.continuousOn {x₀ : Fin n → ℝ} {y : ℝ → Fin n → ℝ}
    (hy : G.IsTrajectory x₀ y) {s : Set ℝ} (hs : s ⊆ Ici 0) : ContinuousOn y s :=
  fun _ ht => (hy.continuousAt (hs ht)).continuousWithinAt

/-- A trajectory is bounded on each time interval `[0, T]`. -/
theorem ReactionSystem.IsTrajectory.exists_bound {x₀ : Fin n → ℝ} {y : ℝ → Fin n → ℝ}
    (hy : G.IsTrajectory x₀ y) (T : ℝ) : ∃ M, ∀ t ∈ Icc 0 T, ‖y t‖ ≤ M :=
  (isCompact_Icc.exists_bound_of_continuousOn (hy.continuousOn fun _ ht => ht.1))

theorem mulVec_f_eq_zero {W : Matrix (Fin d) (Fin n) ℝ} (hWN : W * G.N = 0) (x : Fin n → ℝ) :
    W.mulVec (G.f x) = 0 := by
  simp only [ReactionSystem.f, Matrix.mulVec_mulVec, hWN, Matrix.zero_mulVec]

/-- **Trajectories keep the conservation laws.** If `W N = 0`, then `W x(t) = W x(0)` along a
trajectory for every `t ≥ 0`. -/
theorem ReactionSystem.IsTrajectory.mulVec_eq {W : Matrix (Fin d) (Fin n) ℝ} (hWN : W * G.N = 0)
    {x₀ : Fin n → ℝ} {y : ℝ → Fin n → ℝ} (hy : G.IsTrajectory x₀ y) {t : ℝ} (ht : 0 ≤ t) :
    W.mulVec (y t) = W.mulVec x₀ := by
  let L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin W)
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun s => W.mulVec (y s)) 0 s := by
    intro s hs
    have := L.hasFDerivAt.comp_hasDerivAt s (hy.2 s hs)
    rw [show L (G.f (y s)) = 0 from mulVec_f_eq_zero hWN _] at this
    exact this
  have := constant_of_has_deriv_right_zero (f := fun s => W.mulVec (y s)) (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simpa [hy.1] using this

/-- The square of the positive part has derivative twice the positive part. -/
theorem hasDerivAt_max_zero_sq (s : ℝ) :
    HasDerivAt (fun u : ℝ => (max 0 u) ^ 2) (2 * max 0 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h : (fun u : ℝ => (max 0 u) ^ 2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds hs] with u hu
      rw [max_eq_left hu.le]; ring
    rw [max_eq_left hs.le, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    have h : slope (fun u : ℝ => (max 0 u) ^ 2) 0 = fun u => max 0 u * (max 0 u / u) := by
      funext u
      simp only [slope_def_field, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero]
      ring
    rw [h]
    have h1 : Tendsto (fun u : ℝ => max 0 u) (𝓝[≠] 0) (𝓝 0) := by
      have := ((continuous_const (y := (0 : ℝ))).max continuous_id).tendsto (0 : ℝ)
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : ∀ u : ℝ, |max 0 u / u| ≤ 1 := by
      intro u
      rcases le_or_gt u 0 with hu | hu
      · rw [max_eq_left hu, zero_div, abs_zero]; exact zero_le_one
      · rw [max_eq_right hu.le, div_self hu.ne', abs_one]
    have := h1.zero_mul_isBoundedUnder_le (g := fun u : ℝ => max 0 u / u)
      ⟨1, eventually_map.2 (Eventually.of_forall fun u => by simpa using h2 u)⟩
    simpa using this
  · have h : (fun u : ℝ => (max 0 u) ^ 2) =ᶠ[𝓝 s] fun u => u ^ 2 := by
      filter_upwards [eventually_gt_nhds hs] with u hu
      rw [max_eq_right hu.le]
    rw [max_eq_right hs.le]
    have := hasDerivAt_pow 2 s
    norm_num at this
    exact this.congr_of_eventuallyEq h

/-- **The nonnegative orthant is forward invariant.** A trajectory of an admissible system from a
nonnegative point stays nonnegative.

Source: derived here, by a Gronwall estimate for the sum of the squared negative parts; the
source assumes it, citing its condition (22). -/
theorem ReactionSystem.IsTrajectory.nonneg (hG : G.Admissible) {x₀ : Fin n → ℝ}
    {y : ℝ → Fin n → ℝ} (hy : G.IsTrajectory x₀ y) (hx₀ : ∀ i, 0 ≤ x₀ i) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) : 0 ≤ y t i := by
  obtain ⟨M, hM⟩ := hy.exists_bound t
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall (ReactionSystem.contDiff_f hG)
    (0 : Fin n → ℝ) M
  let neg : ℝ → Fin n → ℝ := fun s j => max 0 (-y s j)
  let w : ℝ → ℝ := fun s => ∑ j, (neg s j) ^ 2
  let w' : ℝ → ℝ := fun s => ∑ j, 2 * neg s j * (-G.f (y s) j)
  have hneg0 : ∀ s j, 0 ≤ neg s j := fun s j => le_max_left _ _
  have hw0 : ∀ s, 0 ≤ w s := fun s => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hderiv : ∀ s, 0 ≤ s → HasDerivAt w (w' s) s := by
    intro s hs
    have hc : ∀ j, HasDerivAt (fun s => -y s j) (-G.f (y s) j) s :=
      fun j => ((hasDerivAt_pi.1 (hy.2 s hs)) j).neg
    have := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (hasDerivAt_max_zero_sq (-y s j)).comp s (hc j))
    simpa only [w, w', neg, Function.comp_def, mul_assoc] using this
  have hneg_le : ∀ s j, neg s j ≤ Real.sqrt (w s) := by
    intro s j
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun j => (neg s j) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hbound : ∀ s ∈ Ico (0 : ℝ) t, w' s ≤ (2 * n * L) * w s + 0 := by
    intro s hs
    have hys : y s ∈ closedBall (0 : Fin n → ℝ) M :=
      mem_closedBall_zero_iff.2 (hM s ⟨hs.1, hs.2.le⟩)
    let p : Fin n → ℝ := fun j => max (y s j) 0
    have hp0 : ∀ j, 0 ≤ p j := fun j => le_max_right _ _
    have hps : p ∈ closedBall (0 : Fin n → ℝ) M := by
      rw [mem_closedBall_zero_iff] at hys ⊢
      refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) hys)).2 fun j => ?_
      refine le_trans ?_ ((norm_le_pi_norm (y s) j).trans hys)
      simp only [p, Real.norm_eq_abs]
      rcases le_or_gt (y s j) 0 with h | h
      · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left h.le]
    have hpy : ‖p - y s‖ ≤ Real.sqrt (w s) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      have : (p - y s) j = neg s j := by
        simp only [Pi.sub_apply, p, neg]
        rcases le_or_gt (y s j) 0 with h | h
        · rw [max_eq_right h, max_eq_right (neg_nonneg.2 h)]; ring
        · rw [max_eq_left h.le, max_eq_left (neg_nonpos.2 h.le)]; ring
      rw [this, Real.norm_eq_abs, abs_of_nonneg (hneg0 s j)]
      exact hneg_le s j
    have hlip : ‖G.f p - G.f (y s)‖ ≤ L * Real.sqrt (w s) := by
      have := hL.norm_sub_le hps hys
      exact this.trans (mul_le_mul_of_nonneg_left hpy L.2)
    have hterm : ∀ j, 2 * neg s j * (-G.f (y s) j) ≤ 2 * L * w s := by
      intro j
      have h1 : neg s j * (-G.f (y s) j) ≤ neg s j * (G.f p j - G.f (y s) j) := by
        rcases eq_or_lt_of_le (hneg0 s j) with h | h
        · rw [← h, zero_mul, zero_mul]
        · apply mul_le_mul_of_nonneg_left _ h.le
          have hyj : y s j < 0 := by
            by_contra hc
            have : neg s j = 0 := max_eq_left (neg_nonpos.2 (not_lt.1 hc))
            linarith
          have hpj : p j = 0 := max_eq_right hyj.le
          have := ReactionSystem.f_nonneg_of_eq_zero hG hp0 hpj
          linarith
      have h2 : G.f p j - G.f (y s) j ≤ L * Real.sqrt (w s) := by
        have := (norm_le_pi_norm (G.f p - G.f (y s)) j).trans hlip
        rw [Pi.sub_apply, Real.norm_eq_abs] at this
        exact (le_abs_self _).trans this
      have h3 : neg s j * (G.f p j - G.f (y s) j) ≤ Real.sqrt (w s) * (L * Real.sqrt (w s)) :=
        (mul_le_mul_of_nonneg_left h2 (hneg0 s j)).trans
          (mul_le_mul_of_nonneg_right (hneg_le s j)
            (mul_nonneg L.2 (Real.sqrt_nonneg _)))
      have h4 : Real.sqrt (w s) * (L * Real.sqrt (w s)) = L * w s := by
        rw [mul_comm, mul_assoc, Real.mul_self_sqrt (hw0 s)]
      nlinarith
    calc w' s = ∑ j, 2 * neg s j * (-G.f (y s) j) := rfl
      _ ≤ ∑ _j : Fin n, 2 * L * w s := Finset.sum_le_sum fun j _ => hterm j
      _ = (2 * n * L) * w s + 0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (f := w) (f' := w') (δ := 0)
    (K := 2 * n * L) (ε := 0) (a := 0) (b := t)
    (fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt)
    (fun s hs r hr => (hderiv s hs.1).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [w, neg, hy.1, hx₀]) hbound t ⟨ht, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0_δ0] at hgron
  have hwt : w t = 0 := le_antisymm hgron (hw0 t)
  have : neg t i = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (neg t j))).1 hwt i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have : max 0 (-y t i) = 0 := this
  linarith [le_max_right 0 (-y t i)]

/-- **Uniqueness of trajectories.** Two trajectories of an admissible system from the same point
agree at every time `t ≥ 0`. -/
theorem ReactionSystem.IsTrajectory.eq_of_isTrajectory (hG : G.Admissible) {x₀ : Fin n → ℝ}
    {y z : ℝ → Fin n → ℝ} (hy : G.IsTrajectory x₀ y) (hz : G.IsTrajectory x₀ z) {t : ℝ}
    (ht : 0 ≤ t) : y t = z t := by
  obtain ⟨M₁, hM₁⟩ := hy.exists_bound t
  obtain ⟨M₂, hM₂⟩ := hz.exists_bound t
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall (ReactionSystem.contDiff_f hG)
    (0 : Fin n → ℝ) (max M₁ M₂)
  have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => G.f)
    (s := fun _ => closedBall (0 : Fin n → ℝ) (max M₁ M₂)) (K := L) (a := 0) (b := t)
    (fun _ _ => hL) (hy.continuousOn fun _ hs => hs.1)
    (fun s hs => (hy.2 s hs.1).hasDerivWithinAt)
    (fun s hs => mem_closedBall_zero_iff.2 ((hM₁ s ⟨hs.1, hs.2.le⟩).trans (le_max_left _ _)))
    (hz.continuousOn fun _ hs => hs.1) (fun s hs => (hz.2 s hs.1).hasDerivWithinAt)
    (fun s hs => mem_closedBall_zero_iff.2 ((hM₂ s ⟨hs.1, hs.2.le⟩).trans (le_max_right _ _)))
    (hy.1.trans hz.1.symm)
  exact this ⟨ht, le_rfl⟩

/-- **Continuous dependence on the initial point.** Let `g` be a `C¹` vector field on a
finite-dimensional real normed space and `y₀` a solution of `ẏ = g(y)` on `[0, ∞)`. For each
`T`, every solution starting close enough to `y₀ 0` stays within `C · dist (y 0) (y₀ 0)` of `y₀`
on `[0, T]`, for a constant `C`.

Source: derived here, from Grönwall's inequality. -/
theorem exists_dist_le_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E} (hg : ContDiff ℝ 1 g) {y₀ : ℝ → E}
    (hy₀ : ∀ t, 0 ≤ t → HasDerivAt y₀ (g (y₀ t)) t) (T : ℝ) :
    ∃ δ > 0, ∃ C, ∀ y : ℝ → E, (∀ t, 0 ≤ t → HasDerivAt y (g (y t)) t) →
      dist (y 0) (y₀ 0) < δ → ∀ t ∈ Icc 0 T, dist (y t) (y₀ t) ≤ C * dist (y 0) (y₀ 0) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨1, one_pos, 0, fun _ _ _ t ht => absurd (ht.1.trans ht.2) (not_le.2 hT)⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Icc 0 T, ‖y₀ t‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn
      (fun t ht => (hy₀ t ht.1).continuousAt.continuousWithinAt)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall hg (0 : E) (M + 1)
  set C := Real.exp (L * max T 0) with hCdef
  have hC1 : 1 ≤ C := Real.one_le_exp (mul_nonneg L.2 (le_max_right _ _))
  have hexp : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (L * (t - 0)) ≤ C := by
    intro t ht
    rw [sub_zero]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left _ _)) L.2)
  refine ⟨1 / (2 * C), by positivity, C, fun y hy h0 => ?_⟩
  have hM0 : ∀ t ∈ Icc (0 : ℝ) T, y₀ t ∈ closedBall (0 : E) (M + 1) := fun t ht =>
    mem_closedBall_zero_iff.2 ((hM t ht).trans (by linarith))
  have hδ : dist (y 0) (y₀ 0) * C ≤ 1 / 2 := by
    have := mul_lt_mul_of_pos_right h0 (by positivity : (0 : ℝ) < C)
    have hC0 : (0 : ℝ) < C := by positivity
    calc dist (y 0) (y₀ 0) * C ≤ 1 / (2 * C) * C := this.le
      _ = 1 / 2 := by field_simp
  have hgron : ∀ t ∈ Icc (0 : ℝ) T, Icc 0 t ⊆ {u | ‖y u‖ ≤ M + 1} →
      dist (y t) (y₀ t) ≤ C * dist (y 0) (y₀ 0) := by
    intro t ht hsub
    have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => g)
      (s := fun _ => closedBall (0 : E) (M + 1)) (K := L) (a := 0) (b := t)
      (fun _ _ => hL) (fun u hu => (hy u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hy u hu.1).hasDerivWithinAt)
      (fun u hu => mem_closedBall_zero_iff.2 (hsub ⟨hu.1, hu.2.le⟩))
      (fun u hu => (hy₀ u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hy₀ u hu.1).hasDerivWithinAt)
      (fun u hu => hM0 u ⟨hu.1, hu.2.le.trans ht.2⟩) le_rfl t ⟨ht.1, le_rfl⟩
    calc dist (y t) (y₀ t) ≤ dist (y 0) (y₀ 0) * Real.exp (L * (t - 0)) := this
      _ ≤ dist (y 0) (y₀ 0) * C := mul_le_mul_of_nonneg_left (hexp t ht) dist_nonneg
      _ = C * dist (y 0) (y₀ 0) := mul_comm _ _
  have hstay : Icc 0 T ⊆ {u | ‖y u‖ ≤ M + 1} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    · rw [inter_comm]
      exact ContinuousOn.preimage_isClosed_of_isClosed
        (fun u (hu : u ∈ Icc (0 : ℝ) T) => (hy u hu.1).continuousAt.continuousWithinAt)
        isClosed_Icc (isClosed_le continuous_norm continuous_const)
    · change ‖y 0‖ ≤ M + 1
      have h1 := hM 0 ⟨le_rfl, hT⟩
      have h2 : dist (y 0) (y₀ 0) ≤ 1 / 2 := by nlinarith [dist_nonneg (x := y 0) (y := y₀ 0)]
      calc ‖y 0‖ ≤ ‖y₀ 0‖ + dist (y 0) (y₀ 0) := by
            rw [dist_eq_norm]; linarith [norm_sub_norm_le (y 0) (y₀ 0)]
        _ ≤ M + 1 := by linarith
    · intro t ht hsub
      have hb := hgron t ⟨ht.1, ht.2.le⟩ hsub
      have hyt : ‖y t‖ < M + 1 := by
        have h1 := hM t ⟨ht.1, ht.2.le⟩
        have h2 : C * dist (y 0) (y₀ 0) ≤ 1 / 2 := by linarith
        calc ‖y t‖ ≤ ‖y₀ t‖ + dist (y t) (y₀ t) := by
              rw [dist_eq_norm]; linarith [norm_sub_norm_le (y t) (y₀ t)]
          _ < M + 1 := by linarith
      have hev : ∀ᶠ u in 𝓝 t, ‖y u‖ < M + 1 :=
        ((continuous_norm.continuousAt).comp (hy t ht.1).continuousAt).eventually
          (gt_mem_nhds hyt)
      filter_upwards [nhdsWithin_le_nhds hev] with u hu
      exact hu.le
  intro t ht
  exact hgron t ht fun u hu => hstay ⟨hu.1, hu.2.trans ht.2⟩

/-! ### The flow -/

/-- The flow of the system: the value at time `t` of a chosen trajectory from `x`, when one
exists, and `x` otherwise. -/
def ReactionSystem.flow (G : ReactionSystem n ℓ) (t : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if h : ∃ y, G.IsTrajectory x y then h.choose t else x

theorem ReactionSystem.isTrajectory_flow {x : Fin n → ℝ} (h : ∃ y, G.IsTrajectory x y) :
    G.IsTrajectory x (fun t => G.flow t x) := by
  have : (fun t => G.flow t x) = h.choose := by
    funext t; simp only [ReactionSystem.flow, h, dite_true]
  rw [this]; exact h.choose_spec

theorem ReactionSystem.flow_eq (hG : G.Admissible) {x : Fin n → ℝ} {y : ℝ → Fin n → ℝ}
    (hy : G.IsTrajectory x y) {t : ℝ} (ht : 0 ≤ t) : G.flow t x = y t :=
  ((G.isTrajectory_flow ⟨y, hy⟩).eq_of_isTrajectory hG hy ht)

theorem ReactionSystem.flow_zero {x : Fin n → ℝ} (h : ∃ y, G.IsTrajectory x y) :
    G.flow 0 x = x :=
  (G.isTrajectory_flow h).1

variable {W : Matrix (Fin d) (Fin n) ℝ} {c : Fin d → ℝ}

/-- The flow keeps the class `P_c`. -/
theorem ReactionSystem.flow_mem_classSet (hG : G.Admissible) (hWN : W * G.N = 0)
    (hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y) {x : Fin n → ℝ}
    (hx : x ∈ classSet W c) {t : ℝ} (ht : 0 ≤ t) : G.flow t x ∈ classSet W c := by
  have hy := G.isTrajectory_flow (hex x hx)
  exact ⟨fun i => hy.nonneg hG hx.1 ht i, (hy.mulVec_eq hWN ht).trans hx.2⟩

/-- **The semigroup property of the flow.** -/
theorem ReactionSystem.flow_add (hG : G.Admissible)
    (hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y) {x : Fin n → ℝ}
    (hx : x ∈ classSet W c) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G.flow (t + s) x = G.flow t (G.flow s x) := by
  have hy := G.isTrajectory_flow (hex x hx)
  have hz : G.IsTrajectory (G.flow s x) (fun u => G.flow (u + s) x) :=
    ⟨by simp, fun u hu => by
      have := (hy.2 (u + s) (add_nonneg hu hs)).comp_add_const u s
      simpa using this⟩
  exact (G.flow_eq hG hz ht).symm

/-- **The flow is continuous** on `[0, ∞) × P_c`. -/
theorem ReactionSystem.continuousOn_flow (hG : G.Admissible)
    (hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) => G.flow p.1 p.2) (Ici 0 ×ˢ classSet W c) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  have hy₀ := G.isTrajectory_flow (hex x₀ hx₀)
  obtain ⟨δ, hδ, C, hC⟩ := exists_dist_le_of_hasDerivAt (ReactionSystem.contDiff_f hG) hy₀.2
    (t₀ + 1)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont : ContinuousAt (fun t => G.flow t x₀) t₀ := hy₀.continuousAt ht₀
  obtain ⟨η₁, hη₁, hη₁'⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (by positivity)
  set C' := max C 1
  refine ⟨min (min η₁ 1) (min δ (ε / 2 / C')), by positivity, ?_⟩
  rintro ⟨t, x⟩ ⟨ht, hx⟩ hd
  simp only [Prod.dist_eq, lt_min_iff, max_lt_iff] at hd ⊢
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩ := hd
  have hy := G.isTrajectory_flow (hex x hx)
  have htT : t ∈ Icc 0 (t₀ + 1) := ⟨ht, by
    rw [Real.dist_eq] at h3
    have := (abs_sub_lt_iff.1 h3).1; linarith⟩
  have hb := hC (fun u => G.flow u x) hy.2 (by simpa [hy.1, hy₀.1] using h6) t htT
  simp only [hy.1, hy₀.1] at hb
  have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb' : dist (G.flow t x) (G.flow t x₀) < ε / 2 := by
    calc dist (G.flow t x) (G.flow t x₀) ≤ C * dist x x₀ := hb
      _ ≤ C' * dist x x₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
      _ < C' * (ε / 2 / C') := mul_lt_mul_of_pos_left h8 hC'0
      _ = ε / 2 := by field_simp
  have hc := hη₁' h1
  calc dist (G.flow t x) (G.flow t₀ x₀) ≤ dist (G.flow t x) (G.flow t x₀) +
        dist (G.flow t x₀) (G.flow t₀ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hb' hc
    _ = ε := add_halves ε

end WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
