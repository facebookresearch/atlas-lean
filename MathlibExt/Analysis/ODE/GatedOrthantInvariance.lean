/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Lipschitz
public import MathlibExt.Analysis.ODE.GronwallIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Nonnegativity for gated differential equations

Section 3.3, equation (3) and Theorem 1 of Philipps, Körner, Vanhoefer, Pathirana and Hasenauer,
*Non-Negative Universal Differential Equations With Applications in Systems Biology*
(arXiv:2406.14246), concern a mechanistic field augmented by a gated learned term. The maps below
are for a fixed but arbitrary choice of parameters; the learned map includes any state features.

We compare each negative coordinate with the simultaneously clamped state, then apply integral
Grönwall to the largest deficit. This does not require a strict outward derivative at a zero,
a globally Lipschitz product, or an extension of the given solution past its interval.

A field that is Lipschitz only on bounded sets is handled by clamping the state coordinatewise
into a cube that contains the solution's values on a compact time interval: the clamped field is
globally Lipschitz, points inward on the faces of the orthant, and agrees with the field along
the solution there (`preserves_nonnegative_of_lipschitzOnWith_of_inward`).
-/

noncomputable section

public section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace MathlibExt.Analysis.ODE

variable {ι : Type*} [Fintype ι]

/-- The mechanistic velocity plus the coordinatewise product of the gate and the learned map. -/
@[expose] def gatedField (f : ℝ → (ι → ℝ) → ι → ℝ) (N U : (ι → ℝ) → ι → ℝ)
    (t : ℝ) (x : ι → ℝ) (i : ι) : ℝ := f t x i + N x i * U x i

/-- Assume that `f t` is `L`-Lipschitz and the gate `N` is `G`-Lipschitz in space, that `f t`
points inward on every face of the nonnegative orthant (`0 ≤ f t y i` when `y ≥ 0` and `y i = 0`),
and that the gate vanishes there (`N y i = 0`). Then at a coordinate with `x i ≤ 0`, including
zero, the outward speed is at most `(L + G * ‖U x‖)` times the sup-norm distance from `x` to its
coordinatewise positive part. Only the value of the learned map at the current state enters the
bound. -/
theorem neg_gatedField_le_of_inward_of_face_zero {f : ℝ → (ι → ℝ) → ι → ℝ} {N U : (ι → ℝ) → ι → ℝ}
    {t : ℝ} {L G : ℝ≥0} (hf : LipschitzWith L (f t)) (hN : LipschitzWith G N)
    (hin : ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ f t y i)
    (hface : ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → N y i = 0)
    (x : ι → ℝ) (i : ι) (hi : x i ≤ 0) :
    -gatedField f N U t x i ≤ ((L : ℝ) + (G : ℝ) * ‖U x‖) * ‖x - (fun j => max (x j) 0)‖ := by
  let y : ι → ℝ := fun j => max (x j) 0
  have hy : ∀ j, 0 ≤ y j := fun j => le_max_right _ _
  have hiy : y i = 0 := max_eq_right hi
  have coord (v w : ι → ℝ) : |v i - w i| ≤ ‖v - w‖ := norm_le_pi_norm (v - w) i
  have h₁ := (coord (f t x) (f t y)).trans (hf.norm_sub_le x y)
  have h₂ := (coord (N x) (N y)).trans (hN.norm_sub_le x y)
  rw [hface y hy i hiy, sub_zero] at h₂
  have hm : |N x i * U x i| ≤ ((G : ℝ) * ‖x - y‖) * ‖U x‖ := by
    rw [abs_mul]
    exact mul_le_mul h₂ (norm_le_pi_norm (U x) i) (abs_nonneg _) (by positivity)
  have h₃ := neg_le_abs (N x i * U x i)
  have h₄ := neg_le_abs (f t x i - f t y i)
  have h₅ := hin y hy i hiy
  change -(f t x i + N x i * U x i) ≤ ((L : ℝ) + (G : ℝ) * ‖U x‖) * ‖x - y‖
  linarith only [h₁, h₄, h₅, hm, h₃]

/-- Compare a scalar coordinate to the primitive of a continuous deficit bound. Only the
part of the curve after its last nonnegative value needs a derivative estimate. -/
private theorem neg_le_integral {a b K : ℝ} {z v d : ℝ → ℝ}
    (hab : a ≤ b) (hz : ContinuousOn z (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hv₀ : ∀ r, 0 ≤ v r) (hK : 0 ≤ K) (ha : 0 ≤ z a)
    (hd : ∀ r ∈ Ioo a b, HasDerivAt z (d r) r)
    (hbound : ∀ r ∈ Ioo a b, z r < 0 → -d r ≤ K * v r) :
    -z b ≤ K * ∫ r in a..b, v r := by
  let S := Icc a b ∩ z ⁻¹' Ici 0
  have hS : IsClosed S := hz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨s, hs, hlast⟩ := (isCompact_Icc.of_isClosed_subset hS inter_subset_left).exists_isMaxOn
    (show S.Nonempty from ⟨a, ⟨⟨le_rfl, hab⟩, ha⟩⟩) continuous_id.continuousOn
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1.1
  let p : ℝ → ℝ := fun u => ∫ r in a..u, v r
  have hp : ContinuousOn p (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
      (f := v) (by rw [uIcc_of_le hab]; exact hv.integrableOn_Icc)
    simpa only [uIcc_of_le hab] using h
  have hmono : MonotoneOn (fun r => z r + K * p r) (Icc s b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun r => d r + K * v r) (convex_Icc ..)
    · exact (hz.mono hsub).add (continuousOn_const.mul (hp.mono hsub))
    · intro r hr
      rw [interior_Icc] at hr ⊢
      have hr' : r ∈ Ioo a b := ⟨hs.1.1.trans_lt hr.1, hr.2⟩
      have hmem := Icc_mem_nhds hr'.1 hr'.2
      have hv' := hv.continuousAt hmem
      have hi : IntervalIntegrable v volume a r := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hr'.1.le]
        exact hv.mono (Icc_subset_Icc_right hr'.2.le)
      have hmeas : StronglyMeasurableAtFilter v (𝓝 r) :=
        ⟨Icc a b, hmem, hv.aestronglyMeasurable measurableSet_Icc⟩
      have hp' := intervalIntegral.integral_hasDerivAt_right hi hmeas hv'
      exact ((hd r hr').add (hp'.const_mul K)).hasDerivWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hneg : z r < 0 := by
        by_contra! hn
        exact (not_le_of_gt hr.1) (hlast (show r ∈ S from ⟨hsub ⟨hr.1.le, hr.2.le⟩, hn⟩))
      linarith [hbound r ⟨hs.1.1.trans_lt hr.1, hr.2⟩ hneg]
  have hle := hmono (left_mem_Icc.mpr hs.1.2) (right_mem_Icc.mpr hs.1.2) hs.1.2
  have hps : 0 ≤ p s := intervalIntegral.integral_nonneg_of_forall hs.1.1 hv₀
  have hzs : 0 ≤ z s := hs.2
  change -z b ≤ K * p b
  dsimp only at hle
  linarith [mul_nonneg hK hps]

/-- Take finitely many real coordinates, an order-connected time set `I` and a solution `x` of
the gated equation on `I` (derivatives taken within `I`) that is nonnegative at a time `a ∈ I`.
Assume that the mechanistic field `f t` is Lipschitz in space with a constant uniform on each
compact time subinterval of `I` (no Lipschitz estimate in time is required), that it points
inward on every face of the nonnegative orthant, that the gate `N` and the learned map `U` are
Lipschitz, and that the gate vanishes on those faces (`N y i = 0` when `y ≥ 0` and `y i = 0`).
Then `x b` is nonnegative at every later time `b ∈ I`. -/
theorem gatedField_preserves_nonnegative_of_inward_of_face_zero
    {f : ℝ → (ι → ℝ) → ι → ℝ} {N U : (ι → ℝ) → ι → ℝ}
    {I : Set ℝ} (hI : OrdConnected I)
    (hf : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∃ L, ∀ t ∈ Icc a b, LipschitzWith L (f t))
    (hin : ∀ t ∈ I, ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ f t y i)
    {G H : ℝ≥0} (hN : LipschitzWith G N) (hU : LipschitzWith H U)
    (hface : ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → N y i = 0)
    {x : ℝ → ι → ℝ} (hx : ∀ t ∈ I, HasDerivWithinAt x (gatedField f N U t (x t)) I t)
    {a : ℝ} (ha : a ∈ I) (h₀ : ∀ i, 0 ≤ x a i) :
    ∀ b ∈ I, a ≤ b → ∀ i, 0 ≤ x b i := by
  intro b hb hab
  have hsub : Icc a b ⊆ I := hI.out ha hb
  obtain ⟨L, hL⟩ := hf a ha b hb hab
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx t (hsub ht)).continuousWithinAt.mono hsub
  let v : ℝ → ℝ := fun r => ‖x r - (fun j => max (x r j) 0)‖
  have hvc : ContinuousOn v (Icc a b) := by
    apply ContinuousOn.norm (hxc.sub ?_)
    exact continuousOn_pi.mpr fun j =>
      ((continuous_apply j).comp_continuousOn hxc).sup continuousOn_const
  have hv₀ (t : ℝ) : 0 ≤ v t := norm_nonneg _
  obtain ⟨m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    (hU.continuous.comp_continuousOn hxc).norm
  let K : ℝ := (L : ℝ) + (G : ℝ) * ‖U (x m)‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have bound (t : ℝ) (ht : t ∈ Icc a b) (i : ι) : -x t i ≤ K * ∫ r in a..t, v r := by
    have hsub' : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    apply neg_le_integral (d := fun r => gatedField f N U r (x r) i) ht.1
      (((continuous_apply i).comp_continuousOn hxc).mono hsub') (hvc.mono hsub') hv₀ hK (h₀ i)
    · intro r hr
      have hs' := hsub (hsub' ⟨hr.1.le, hr.2.le⟩)
      exact ((hasDerivWithinAt_pi.mp (hx r hs') i).mono (hsub'.trans hsub)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
    · intro r hr hneg
      have hr' := hsub' ⟨hr.1.le, hr.2.le⟩
      exact (neg_gatedField_le_of_inward_of_face_zero (hL r hr') hN (hin r (hsub hr')) hface
          (x r) i hneg.le).trans
        (mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmax hr') G.coe_nonneg)) (hv₀ r))
  have hvle (t : ℝ) (ht : t ∈ Icc a b) : v t ≤ K * ∫ r in a..t, v r := by
    have hpos := mul_nonneg hK (intervalIntegral.integral_nonneg_of_forall (μ := volume) ht.1 hv₀)
    apply (pi_norm_le_iff_of_nonneg hpos).2
    intro i
    change |x t i - max (x t i) 0| ≤ _
    rcases le_total (x t i) 0 with h | h
    · simpa [max_eq_right h, abs_of_nonpos h] using bound t ht i
    · simpa [max_eq_left h] using hpos
  have hshift : MapsTo (fun r : ℝ => r + a) (Icc 0 (b - a)) (Icc a b) := by
    intro r hr; constructor <;> linarith [hr.1, hr.2]
  have hgr := le_mul_exp_of_le_add_integral (u := fun r => v (r + a)) (a := 0) hK
    ((hvc.comp (continuous_id.add continuous_const).continuousOn hshift).integrableOn_Icc)
    (fun r _ => hv₀ (r + a)) (fun r hr => by
      rw [zero_add, intervalIntegral.integral_comp_add_right]; simpa using hvle (r + a) (hshift hr))
  have hend := hgr (b - a) (right_mem_Icc.mpr (sub_nonneg.mpr hab))
  have hz : v b = 0 := le_antisymm (by simpa using hend) (hv₀ b)
  have he := sub_eq_zero.mp (norm_eq_zero.mp hz)
  intro i
  exact (le_max_right (x b i) 0).trans_eq (congrFun he i).symm

/-- For a `G`-Lipschitz (hence continuous) gate `N` and a state with `x i = 0`, if the `i`-th
gate tends to zero as the `i`-th coordinate tends to zero with the other coordinates fixed (a
punctured limit), then `N x i = 0`. -/
theorem gate_eq_zero_of_lipschitzWith_of_coord_eq_zero_of_tendsto [DecidableEq ι]
    {N : (ι → ℝ) → ι → ℝ} {G : ℝ≥0}
    (hN : LipschitzWith G N) (x : ι → ℝ) (i : ι) (hi : x i = 0)
    (hlim : Tendsto (fun r => N (Function.update x i r) i) (𝓝[≠] (0 : ℝ)) (𝓝 0)) :
    N x i = 0 := by
  have hcont := hN.continuous
  have hc : Continuous (fun r => N (Function.update x i r) i) := by fun_prop
  have h := tendsto_nhds_unique ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) hlim
  simpa only [← hi, Function.update_eq_self] using h

/-- Source-limit form, under the hypotheses of
`gatedField_preserves_nonnegative_of_inward_of_face_zero` except the face-zero law of the gate:
finitely many real coordinates, a solution on an order-connected `I` that is nonnegative at
`a ∈ I`, a spatial Lipschitz bound for `f` uniform on each compact time subinterval, inward drift
on every face, and Lipschitz `N` and `U`. Instead of `N y i = 0` on the faces, assume that for
every state `y` the `i`-th gate tends to zero as the `i`-th coordinate tends to zero with the
other coordinates fixed (a punctured limit); continuity of `N` recovers the face law. Then `x b`
is nonnegative at every later time `b ∈ I`. -/
theorem gatedField_preserves_nonnegative_of_inward_of_tendsto [DecidableEq ι]
    {f : ℝ → (ι → ℝ) → ι → ℝ} {N U : (ι → ℝ) → ι → ℝ} {I : Set ℝ} (hI : OrdConnected I)
    (hf : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∃ L, ∀ t ∈ Icc a b, LipschitzWith L (f t))
    (hin : ∀ t ∈ I, ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ f t y i)
    {G H : ℝ≥0} (hN : LipschitzWith G N) (hU : LipschitzWith H U)
    (hlim : ∀ (y : ι → ℝ) (i : ι), Tendsto (fun r => N (Function.update y i r) i) (𝓝[≠] 0) (𝓝 0))
    {x : ℝ → ι → ℝ} (hx : ∀ t ∈ I, HasDerivWithinAt x (gatedField f N U t (x t)) I t)
    {a : ℝ} (ha : a ∈ I) (h₀ : ∀ i, 0 ≤ x a i) :
    ∀ b ∈ I, a ≤ b → ∀ i, 0 ≤ x b i :=
  gatedField_preserves_nonnegative_of_inward_of_face_zero hI hf hin hN hU
    (fun y _ i hi => gate_eq_zero_of_lipschitzWith_of_coord_eq_zero_of_tendsto hN y i hi (hlim y i))
    hx ha h₀

/-- **Orthant invariance for fields Lipschitz on bounded sets.** Take finitely many real
coordinates, an order-connected time set `I` and a solution `x` of `x' = f t x` on `I`
(derivatives taken within `I`) that is nonnegative at a time `a ∈ I`. Assume that for every
compact time interval `[s, u] ⊆ I` and every radius `R`, the fields `f t` at the times
`t ∈ [s, u]` are Lipschitz with one constant on the closed ball of radius `R` about `0` of the
sup norm, and that `f t` points inward on every face of the nonnegative orthant
(`0 ≤ f t y i` when `y ≥ 0` and `y i = 0`). Then `x b` is nonnegative at every later time
`b ∈ I`.

Source: derived here. -/
theorem preserves_nonnegative_of_lipschitzOnWith_of_inward {f : ℝ → (ι → ℝ) → ι → ℝ}
    {I : Set ℝ} (hI : OrdConnected I)
    (hf : ∀ s ∈ I, ∀ u ∈ I, s ≤ u → ∀ R : ℝ, ∃ L, ∀ t ∈ Icc s u,
      LipschitzOnWith L (f t) (Metric.closedBall 0 R))
    (hin : ∀ t ∈ I, ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ f t y i)
    {x : ℝ → ι → ℝ} (hx : ∀ t ∈ I, HasDerivWithinAt x (f t (x t)) I t)
    {a : ℝ} (ha : a ∈ I) (h₀ : ∀ i, 0 ≤ x a i) :
    ∀ b ∈ I, a ≤ b → ∀ i, 0 ≤ x b i := by
  intro b hb hab
  have hsub : Icc a b ⊆ I := hI.out ha hb
  have hxc : ContinuousOn x (Icc a b) := fun t ht => (hx t (hsub ht)).continuousWithinAt.mono hsub
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  set R := max R₀ 0 with hRdef
  have hR : 0 ≤ R := le_max_right _ _
  have hxR : ∀ t ∈ Icc a b, ‖x t‖ ≤ R := fun t ht => (hR₀ t ht).trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := hf a ha b hb hab R
  -- Clamp each coordinate to `[-R, R]`: a `1`-Lipschitz map onto the closed ball of radius `R`.
  let c : (ι → ℝ) → ι → ℝ := fun y j => max (-R) (min R (y j))
  have hc_mem : ∀ y, c y ∈ Metric.closedBall (0 : ι → ℝ) R := fun y => by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hR).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hc_eq : ∀ y : ι → ℝ, ‖y‖ ≤ R → c y = y := fun y hy => by
    funext j
    have h := (norm_le_pi_norm y j).trans hy
    rw [Real.norm_eq_abs, abs_le] at h
    simp only [c, min_eq_right h.2, max_eq_right h.1]
  have hc_lip : LipschitzWith 1 c := LipschitzWith.mk_one fun y z => by
    refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
    calc dist (c y j) (c z j) ≤ dist (y j) (z j) := by
          simpa using ((LipschitzWith.id.const_min R).const_max (-R)).dist_le_mul (y j) (z j)
      _ ≤ dist y z := dist_le_pi_dist y z j
  let g : ℝ → (ι → ℝ) → ι → ℝ := fun t y => f t (c y)
  have hg : ∀ t ∈ Icc a b, LipschitzWith L (g t) := fun t ht => by
    have h := lipschitzOnWith_univ.mp
      ((hL t ht).comp hc_lip.lipschitzOnWith (fun y _ => hc_mem y))
    rw [mul_one] at h
    exact h
  have hgin : ∀ t ∈ Icc a b, ∀ y : ι → ℝ, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → 0 ≤ g t y i := by
    intro t ht y hy i hi
    refine hin t (hsub ht) (c y) (fun j => le_max_of_le_right (le_min hR (hy j))) i ?_
    simp only [c, hi, min_eq_right hR, max_eq_right (neg_nonpos.mpr hR)]
  have hxg : ∀ t ∈ Icc a b,
      HasDerivWithinAt x (gatedField g (fun _ => 0) (fun _ => 0) t (x t)) (Icc a b) t := by
    intro t ht
    have h : gatedField g (fun _ => 0) (fun _ => 0) t (x t) = f t (x t) := by
      funext i
      simp only [gatedField, g, hc_eq _ (hxR t ht), Pi.zero_apply, mul_zero, add_zero]
    rw [h]
    exact (hx t (hsub ht)).mono hsub
  exact gatedField_preserves_nonnegative_of_inward_of_face_zero (G := 0) (H := 0) ordConnected_Icc
    (fun s hs u hu _ => ⟨L, fun t ht => hg t ⟨hs.1.trans ht.1, ht.2.trans hu.2⟩⟩)
    hgin (LipschitzWith.const 0) (LipschitzWith.const 0) (fun _ _ _ _ => rfl) hxg
    (left_mem_Icc.mpr hab) h₀ b (right_mem_Icc.mpr hab) hab

end MathlibExt.Analysis.ODE
