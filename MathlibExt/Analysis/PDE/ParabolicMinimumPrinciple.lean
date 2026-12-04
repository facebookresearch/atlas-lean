/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A backward parabolic minimum principle on the real line

This file gives a comparison theorem for a scalar function on a time interval and
the whole real line. The proof adds a positive quadratic barrier in space,
uses a compact rectangle, and then removes the barrier.

The proof is adapted from this repository's formalization of Auffinger and Chen's
paper *The Parisi formula has a unique minimizer* (arXiv:1402.5132),
`FormalizedPapers/Probability/AuffingerChen2014/Parisi/StrictConvexity.lean`.
-/

open Filter Topology

namespace Real

private lemma second_derivative_nonneg_of_isLocalMin {f : ℝ → ℝ} {x v : ℝ}
    (hf : ∀ᶠ z in nhds x, DifferentiableAt ℝ f z) (hmin : IsLocalMin f x)
    (hv : HasDerivAt (deriv f) v x) : 0 ≤ v := by
  by_contra hneg
  have hneg : v < 0 := lt_of_not_ge hneg
  have hzero : deriv f x = 0 := hmin.deriv_eq_zero
  have he := hv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  have he' : ∀ᶠ y in nhdsWithin x (Set.Ioi x), deriv f y < 0 := by
    filter_upwards [he.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field, hzero, sub_zero] at hy
    have hz := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hy
    simpa only [zero_mul] using hz
  obtain ⟨b, hxb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he'
  obtain ⟨r, hr, hrmin⟩ := Metric.mem_nhds_iff.mp (hmin.and hf)
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min hxb (lt_add_of_pos_right x hr))
  have hball : ∀ z ∈ Set.Icc x y, z ∈ Metric.ball x r := by
    intro z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
    linarith [hy.trans_le (min_le_right b (x + r)), hz.2]
  have hanti : StrictAntiOn f (Set.Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
      (fun z hz => (hrmin (hball z hz)).2.continuousAt.continuousWithinAt)
    intro z hz
    rw [interior_Icc] at hz
    exact hb ⟨hz.1, hz.2.trans (hy.trans_le (min_le_left _ _))⟩
  have hlt := hanti (Set.left_mem_Icc.mpr hxy.le) (Set.right_mem_Icc.mpr hxy.le) hxy
  have hle : f x ≤ f y := by
    exact (hrmin (hball y (Set.right_mem_Icc.mpr hxy.le))).1
  exact hlt.not_ge hle

private lemma right_derivative_nonneg_of_isMinOn_Icc {f : ℝ → ℝ} {s T v : ℝ}
    (hsT : s < T) (hmin : ∀ r ∈ Set.Icc s T, f s ≤ f r)
    (hd : HasDerivWithinAt f v (Set.Ioi s) s) : 0 ≤ v := by
  have hr : ∀ᶠ r in nhdsWithin s (Set.Ioi s), r < T :=
    (eventually_lt_nhds hsT).filter_mono nhdsWithin_le_nhds
  have hlocal : IsLocalMinOn f (Set.Ioi s) s := by
    filter_upwards [self_mem_nhdsWithin, hr] with r hsr hrT
    exact hmin r ⟨hsr.le, hrT.le⟩
  have hone : (1 : ℝ) ∈ posTangentConeAt (Set.Ioi s) s := by
    rw [one_mem_posTangentConeAt_iff_mem_closure, Set.inter_self, closure_Ioi]
    exact le_rfl
  simpa using hlocal.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hone

private lemma nonneg_on_rectangle_of_strict_parabolic_inequality
    (f : ℝ → ℝ → ℝ) {a b l r : ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc l r))
    (hb : ∀ x ∈ Set.Icc l r, 0 ≤ f b x)
    (hl : ∀ s ∈ Set.Icc a b, 0 ≤ f s l)
    (hr : ∀ s ∈ Set.Icc a b, 0 ≤ f s r)
    (hd : ∀ s ∈ Set.Ico a b, ∀ x ∈ Set.Ioo l r, f s x < 0 →
      ∃ ds dx dxx A B : ℝ,
        HasDerivWithinAt (fun t => f t x) ds (Set.Ioi s) s ∧
        (∀ᶠ y in nhds x, DifferentiableAt ℝ (f s) y) ∧
        HasDerivAt (f s) dx x ∧ HasDerivAt (deriv (f s)) dxx x ∧
        0 ≤ A ∧ ds + A * dxx + B * dx < 0) :
    ∀ s ∈ Set.Icc a b, ∀ x ∈ Set.Icc l r, 0 ≤ f s x := by
  intro s hs x hx
  by_contra hn
  have hn : f s x < 0 := lt_of_not_ge hn
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show (Set.Icc a b ×ˢ Set.Icc l r).Nonempty from ⟨(s, x), hs, hx⟩) hc
  change ∀ y ∈ Set.Icc a b ×ˢ Set.Icc l r, f z.1 z.2 ≤ f y.1 y.2 at hmin
  have hzneg : f z.1 z.2 < 0 := (hmin (s, x) ⟨hs, hx⟩).trans_lt hn
  have hztime : z.1 < b := lt_of_le_of_ne hz.1.2 (by
    intro he
    exact hzneg.not_ge (he ▸ hb z.2 hz.2))
  have hzleft : l < z.2 := lt_of_le_of_ne hz.2.1 (by
    intro he
    exact hzneg.not_ge (he ▸ hl z.1 hz.1))
  have hzright : z.2 < r := lt_of_le_of_ne hz.2.2 (by
    intro he
    exact hzneg.not_ge (he ▸ hr z.1 hz.1))
  obtain ⟨ds, dx, dxx, A, B, ht, hxD, hx₁, hx₂, hA, hineq⟩ :=
    hd z.1 ⟨hz.1.1, hztime⟩ z.2 ⟨hzleft, hzright⟩ hzneg
  have hxmin : IsLocalMin (f z.1) z.2 := by
    have hi : Set.Icc l r ∈ nhds z.2 := Icc_mem_nhds hzleft hzright
    filter_upwards [hi] with y hy
    exact hmin (z.1, y) ⟨hz.1, hy⟩
  have hdx : dx = 0 := hxmin.hasDerivAt_eq_zero hx₁
  have hdxx : 0 ≤ dxx := second_derivative_nonneg_of_isLocalMin hxD hxmin hx₂
  have hds : 0 ≤ ds := right_derivative_nonneg_of_isMinOn_Icc hztime (by
    intro t ht'
    exact hmin (t, z.2) ⟨⟨hz.1.1.trans ht'.1, ht'.2⟩, hz.2⟩) ht
  rw [hdx, mul_zero, add_zero] at hineq
  exact (add_nonneg hds (mul_nonneg hA hdxx)).not_gt hineq

/-- Backward parabolic minimum principle on `[a,b] × ℝ`. Suppose `f` is continuous
on the strip and nonnegative at time `b`. For times in `[a,b)`, let `ft` be the right
time derivative and let `fx` and `fxx` be the spatial derivatives. If
`ft + A * fxx + B * fx ≤ 0` wherever `f < 0`, with bounded coefficients and
`A ≥ 0`, a uniform linear lower bound in space implies `f ≥ 0` on the strip. -/
public theorem nonneg_of_parabolic_inequality
    (f ft fx fxx A B : ℝ → ℝ → ℝ) {a b : ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.univ))
    (hb : ∀ x : ℝ, 0 ≤ f b x)
    (ht : ∀ s ∈ Set.Ico a b, ∀ x : ℝ,
      HasDerivWithinAt (fun t => f t x) (ft s x) (Set.Ioi s) s)
    (hx : ∀ s ∈ Set.Ico a b, ∀ x : ℝ, HasDerivAt (f s) (fx s x) x)
    (hxx : ∀ s ∈ Set.Ico a b, ∀ x : ℝ, HasDerivAt (deriv (f s)) (fxx s x) x)
    (hA : ∀ s ∈ Set.Ico a b, ∀ x : ℝ, 0 ≤ A s x)
    (hop : ∀ s ∈ Set.Ico a b, ∀ x : ℝ, f s x < 0 →
      ft s x + A s x * fxx s x + B s x * fx s x ≤ 0)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧
      (∀ s ∈ Set.Ico a b, ∀ x : ℝ, A s x ≤ K ∧ |B s x| ≤ K) ∧
      ∀ s ∈ Set.Icc a b, ∀ x : ℝ, -K * (1 + |x|) ≤ f s x) :
    ∀ s ∈ Set.Icc a b, ∀ x : ℝ, 0 ≤ f s x := by
  obtain ⟨K, hK, hAB, hfb⟩ := hbound
  let C : ℝ := 4 * K + 1
  have hC : 0 < C := by dsimp [C]; linarith
  have hbar : ∀ s ∈ Set.Icc a b, 1 ≤ Real.exp (C * (b - s)) := by
    intro s hs
    exact Real.one_le_exp (mul_nonneg hC.le (sub_nonneg.mpr hs.2))
  have hε : ∀ ε : ℝ, 0 < ε → ∀ s ∈ Set.Icc a b, ∀ x : ℝ,
      0 ≤ f s x + ε * Real.exp (C * (b - s)) * (1 + x ^ 2) := by
    intro ε hε s hs x
    let R : ℝ := 2 * K / ε + |x| + 2
    have hR : 0 < R := by dsimp [R]; positivity
    have hxR : |x| < R := by
      dsimp [R]
      have hdiv : 0 ≤ 2 * K / ε := div_nonneg (by positivity) hε.le
      linarith
    have hKR : 2 * K ≤ ε * R := by
      have he : ε * (2 * K / ε) = 2 * K := by field_simp
      have hp : 0 ≤ ε * (|x| + 2) := mul_nonneg hε.le (by positivity)
      dsimp [R]
      nlinarith
    let g : ℝ → ℝ → ℝ := fun s x =>
      f s x + ε * Real.exp (C * (b - s)) * (1 + x ^ 2)
    have gd₁ : ∀ s y : ℝ,
        HasDerivAt (fun x => ε * Real.exp (C * (b - s)) * (1 + x ^ 2))
          (ε * Real.exp (C * (b - s)) * (2 * y)) y := by
      intro s y
      convert (((hasDerivAt_id y).pow 2).const_add 1).const_mul
        (ε * Real.exp (C * (b - s))) using 1
      all_goals first | rfl | (simp only [id_eq]; ring)
    have gd₂ : ∀ s y : ℝ,
        HasDerivAt (fun x => ε * Real.exp (C * (b - s)) * (2 * x))
          (2 * ε * Real.exp (C * (b - s))) y := by
      intro s y
      convert ((hasDerivAt_id y).const_mul 2).const_mul
        (ε * Real.exp (C * (b - s))) using 1
      all_goals first | rfl | ring
    have gdt : ∀ s y : ℝ,
        HasDerivAt (fun t => ε * Real.exp (C * (b - t)) * (1 + y ^ 2))
          (-C * (ε * Real.exp (C * (b - s))) * (1 + y ^ 2)) s := by
      intro s y
      convert (((((hasDerivAt_id s).const_sub b).const_mul C).exp).const_mul ε).mul_const
        (1 + y ^ 2) using 1
      all_goals first | rfl | (simp only [id_eq]; ring)
    have hends : ∀ t ∈ Set.Icc a b, ∀ y : ℝ, |y| = R → 0 ≤ g t y := by
      intro t ht y hy
      have hysq : y ^ 2 = R ^ 2 := by rw [← sq_abs, hy]
      have hr1 : 1 ≤ R := by
        dsimp [R]
        have hdiv : 0 ≤ 2 * K / ε := div_nonneg (by positivity) hε.le
        linarith [abs_nonneg x]
      have hpow : R ≤ R ^ 2 := by nlinarith
      have h2K : K * (1 + R) ≤ 2 * K * R := by nlinarith
      have hRq : 2 * K * R ≤ ε * R ^ 2 := by
        have hh := mul_le_mul_of_nonneg_right hKR hR.le
        nlinarith
      have heps : ε * R ^ 2 ≤ ε * (1 + R ^ 2) := by nlinarith
      have hexp : ε * (1 + R ^ 2) ≤
          ε * Real.exp (C * (b - t)) * (1 + R ^ 2) := by
        have hh := mul_le_mul_of_nonneg_left (hbar t ht) hε.le
        have hh' := mul_le_mul_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 1 + R ^ 2)
        simpa only [mul_one] using hh'
      have hfbt := hfb t ht y
      rw [hy] at hfbt
      dsimp [g]
      rw [hysq]
      linarith
    have hg := nonneg_on_rectangle_of_strict_parabolic_inequality g
      (hc.mono (Set.prod_mono subset_rfl (Set.subset_univ _)) |>.add
        (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_fst)))).mul
          (continuous_const.add (continuous_snd.pow 2))).continuousOn))
      (by
        intro y _
        dsimp [g]
        exact add_nonneg (hb y) (by positivity))
      (by intro t ht; apply hends t ht; rw [abs_neg, abs_of_pos hR])
      (by intro t ht; apply hends t ht; exact abs_of_pos hR)
      (by
        intro t htt y _ hneg
        let E := ε * Real.exp (C * (b - t))
        have hE : 0 < E := mul_pos hε (Real.exp_pos _)
        refine ⟨ft t y - C * E * (1 + y ^ 2), fx t y + E * (2 * y),
          fxx t y + 2 * E, A t y, B t y, ?_, ?_, ?_, ?_, hA t htt y, ?_⟩
        · convert (ht t htt y).add (gdt t y).hasDerivWithinAt using 1
          dsimp [g, E]
          ring
        · exact Filter.Eventually.of_forall fun z =>
            ((hx t htt z).add (gd₁ t z)).differentiableAt
        · exact (hx t htt y).add (gd₁ t y)
        · have he : deriv (g t) = fun z => fx t z + E * (2 * z) := by
            funext z
            exact ((hx t htt z).add (gd₁ t z)).deriv
          have he' : deriv (f t) = fx t := by funext z; exact (hx t htt z).deriv
          rw [he]
          have hh := hxx t htt y
          rw [he'] at hh
          convert hh.add (gd₂ t y) using 1
          dsimp [E]
          ring
        · have hABt := hAB t htt y
          have hy2 : 2 * |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
          have hBxy : B t y * (2 * y) ≤ K * (1 + y ^ 2) := by
            calc
              B t y * (2 * y) ≤ |B t y * (2 * y)| := le_abs_self _
              _ = |B t y| * (2 * |y|) := by
                rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two]
              _ ≤ K * (2 * |y|) := mul_le_mul_of_nonneg_right hABt.2 (by positivity)
              _ ≤ K * (1 + y ^ 2) := mul_le_mul_of_nonneg_left hy2 hK
          have hLA : -C * (1 + y ^ 2) + 2 * A t y + B t y * (2 * y) < 0 := by
            dsimp [C]
            have hKy := mul_nonneg hK (sq_nonneg y)
            nlinarith [sq_nonneg y, hABt.1]
          have hh := mul_neg_of_pos_of_neg hE hLA
          have hfneg : f t y < 0 := by
            have hp : 0 ≤ ε * Real.exp (C * (b - t)) * (1 + y ^ 2) := by positivity
            dsimp [g] at hneg
            linarith
          have hi := hop t htt y hfneg
          nlinarith)
    exact hg s hs x ⟨by linarith [(neg_abs_le x)], (le_abs_self x).trans hxR.le⟩
  intro s hs x
  by_contra hneg
  have hneg : f s x < 0 := lt_of_not_ge hneg
  let D := Real.exp (C * (b - s)) * (1 + x ^ 2)
  have hD : 0 < D := mul_pos (Real.exp_pos _) (by positivity)
  have hpos : 0 < -f s x / (2 * D) := div_pos (neg_pos.mpr hneg) (mul_pos zero_lt_two hD)
  have he := hε (-f s x / (2 * D)) hpos s hs x
  have hm : -f s x / (2 * D) * Real.exp (C * (b - s)) * (1 + x ^ 2) = -f s x / 2 := by
    rw [mul_assoc]
    change -f s x / (2 * D) * D = _
    field_simp
  rw [hm] at he
  linarith

end Real
