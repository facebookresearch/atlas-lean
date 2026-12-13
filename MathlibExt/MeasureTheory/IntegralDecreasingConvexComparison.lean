/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Comparison of integrals of decreasing convex functions

Let `μ` and `μ'` be positive measures on `(0, ∞)`, finite on each `(0, c]` but possibly of infinite
total mass, such that `∫_0^x μ((0, t]) dt ≤ ∫_0^x μ'((0, t]) dt` for every `x ≥ 0`. Then
`∫ φ dμ ≤ ∫ φ dμ'` for every convex `φ` on `(0, ∞)` that vanishes on `[t_0, ∞)` for some
`t_0 > 0`. Such a function is automatically nonincreasing and nonnegative on `(0, ∞)`. The
integral comparison is the step Oesterlé leaves to the reader at the end of the proof of his
Lemme 3 of §3.3.

## Proof

Let `h = -φ'_+`, minus the right derivative of `φ`: it is nonnegative, nonincreasing and zero on
`[t_0, ∞)`, and `φ(t) = ∫_t^∞ h(u) du` for `t > 0` (fundamental theorem of calculus). By Tonelli,
`∫ φ dμ = ∫ h(u) μ((0, u]) du`. Writing `h(u) = ∫_0^∞ 𝟙_{s < h(u)} ds` and exchanging the integrals,
it is enough that `∫_{S} μ((0, u]) du ≤ ∫_{S} μ'((0, u]) du` for each set `S = {u : s < h(u)}`,
which is an interval with left end `0`, up to its right endpoint; this is the hypothesis.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, the end of the proof of Lemme 3 (p. 316).
-/

@[expose] public section

namespace MetaMathlibExt

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IntegralDecreasingConvex

-- A measure on `ℝ` that is finite on each `(0, c]` is σ-finite on `(0, ∞)`.
private theorem sigmaFinite_restrict_Ioi {μ : Measure ℝ} (hμ : ∀ c : ℝ, μ (Ioc 0 c) ≠ ∞) :
    SigmaFinite (μ.restrict (Ioi 0)) := by
  refine ⟨⟨⟨fun n : ℕ => Iic (n : ℝ), fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
    exact (hμ n).lt_top
  · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨⌈x⌉₊, Nat.le_ceil x⟩

-- For `S` with `Ioo 0 c ⊆ S ⊆ Ioc 0 c`, the hypothesis on the integrated distribution functions
-- compares the integrals over `S`.
private theorem setLIntegral_le_of_Ioo_subset_of_subset_Ioc {F F' : ℝ → ℝ≥0∞} {S : Set ℝ} {c : ℝ}
    (h1 : Ioo 0 c ⊆ S) (h2 : S ⊆ Ioc 0 c)
    (hH : ∫⁻ u in Ioc 0 c, F u ≤ ∫⁻ u in Ioc 0 c, F' u) :
    ∫⁻ u in S, F u ≤ ∫⁻ u in S, F' u :=
  calc ∫⁻ u in S, F u ≤ ∫⁻ u in Ioc 0 c, F u := lintegral_mono_set h2
    _ ≤ ∫⁻ u in Ioc 0 c, F' u := hH
    _ = ∫⁻ u in Ioo 0 c, F' u := setLIntegral_congr Ioo_ae_eq_Ioc.symm
    _ ≤ ∫⁻ u in S, F' u := lintegral_mono_set h1

end IntegralDecreasingConvex

open IntegralDecreasingConvex

/-- **Comparison of integrals of decreasing convex functions.** Let `μ` and `μ'` be positive
measures on `(0, ∞)`, finite on each interval `(0, c]` but possibly of infinite total mass, such
that
$$\int_0^x \mu((0, t])\,dt \le \int_0^x \mu'((0, t])\,dt \qquad \text{for every } x \ge 0.$$
Let `φ : (0, ∞) → ℝ` be convex, with `φ(t) = 0` for every `t ≥ t_0`, for some `t_0 > 0`.
Convexity and this full zero tail force `φ` to be nonincreasing on `(0, ∞)`. Then `φ ≥ 0` on
`(0, ∞)` and
$$\int \varphi\,d\mu \le \int \varphi\,d\mu',$$
as an inequality in `[0, ∞]`.

Here the measures are measures `μ`, `μ'` on `ℝ` restricted to `Ioi 0`, the integrals of the
hypothesis are lower Lebesgue integrals over `Ioc 0 x`, and the conclusion compares the lower
Lebesgue integrals of `ENNReal.ofReal ∘ φ` over `Ioi 0`. For probability measures this is the
comparison behind second-order stochastic dominance, applied to the increasing concave function
`-φ`; those statements concern integrable random variables on a probability space and do not cover
infinite measures.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, the end of the proof of Lemme 3 (p. 316):
"Le lemme en résulte, compte tenu des hypothèses faites sur `μ_1` et `μ'_1`". -/
theorem lintegral_le_of_antitoneOn_convexOn {μ μ' : Measure ℝ} (hμ : ∀ c : ℝ, μ (Ioc 0 c) ≠ ∞)
    (hμ' : ∀ c : ℝ, μ' (Ioc 0 c) ≠ ∞)
    (hH : ∀ x : ℝ, 0 ≤ x → ∫⁻ t in Ioc 0 x, μ (Ioc 0 t) ≤ ∫⁻ t in Ioc 0 x, μ' (Ioc 0 t))
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Ioi 0) φ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hzero : ∀ t : ℝ, t₀ ≤ t → φ t = 0) :
    (∀ t : ℝ, 0 < t → 0 ≤ φ t) ∧
      ∫⁻ t in Ioi 0, ENNReal.ofReal (φ t) ∂μ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (φ t) ∂μ' := by
  -- Convex interpolation gives antitonicity before any integral argument.
  have hinterp {x y z : ℝ} (hx : 0 < x) (hz : 0 < z) (hxy : x < y) (hyz : y < z) :
      φ y ≤ ((z - y) / (z - x)) * φ x + ((y - x) / (z - x)) * φ z := by
    have hzx : 0 < z - x := sub_pos.mpr (hxy.trans hyz)
    have hsum : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by
      field_simp [hzx.ne'] <;> ring
    have hpoint : ((z - y) / (z - x)) * x + ((y - x) / (z - x)) * z = y := by
      field_simp [hzx.ne'] <;> ring
    have h := hconv.2 (show x ∈ Ioi 0 from hx) (show z ∈ Ioi 0 from hz)
      (div_nonneg (sub_nonneg.mpr hyz.le) hzx.le) (div_nonneg (sub_nonneg.mpr hxy.le) hzx.le) hsum
    simpa only [smul_eq_mul, hpoint] using h
  have hanti : AntitoneOn φ (Ioi 0) := by
    intro s hs t _ hst
    have hz : t₀ < t₀ + 1 := by linarith
    by_cases hs₀ : s < t₀
    · -- Interpolate the first zero between `s` and a strictly later zero.
      have hsnn : 0 ≤ φ s := by
        have h := hinterp hs (ht₀.trans hz) hs₀ hz
        rw [hzero t₀ le_rfl, hzero (t₀ + 1) hz.le, mul_zero, add_zero] at h
        by_contra! hneg
        exact (not_lt_of_ge h)
          (mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr hz) (sub_pos.mpr (hs₀.trans hz))) hneg)
      by_cases ht₀' : t₀ ≤ t
      · rwa [hzero t ht₀']
      · rcases eq_or_lt_of_le hst with rfl | hst
        · exact le_rfl
        have h := hinterp hs (ht₀.trans hz) hst ((lt_of_not_ge ht₀').trans hz)
        rw [hzero (t₀ + 1) hz.le, mul_zero, add_zero] at h
        have hw : (t₀ + 1 - t) / (t₀ + 1 - s) ≤ 1 :=
          (div_le_iff₀ (sub_pos.mpr (hs₀.trans hz))).2 (by linarith)
        exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hsnn)
    · rw [hzero s (le_of_not_gt hs₀), hzero t ((le_of_not_gt hs₀).trans hst)]
  have hnn : ∀ t : ℝ, 0 < t → 0 ≤ φ t := fun t ht => by
    rcases le_total t₀ t with h | h
    · exact (hzero t h).ge
    · rw [← hzero t₀ le_rfl]
      exact hanti ht ht₀ h
  refine ⟨hnn, ?_⟩
  -- The right derivative and `h₀ = -φ'_+` on `(0, ∞)`, `0` elsewhere.
  set d : ℝ → ℝ := fun u => derivWithin φ (Ioi u) u with hd
  have hdmono : MonotoneOn d (Ioi 0) := by
    simpa [interior_Ioi] using hconv.monotoneOn_rightDeriv
  have hdzero : ∀ u : ℝ, t₀ ≤ u → d u = 0 := fun u hu =>
    ((hasDerivWithinAt_const u (Ioi u) (0 : ℝ)).congr
      (fun v hv => hzero v (hu.trans (le_of_lt hv))) (hzero u hu)).derivWithin
      (uniqueDiffWithinAt_Ioi u)
  have hdle : ∀ u : ℝ, 0 < u → d u ≤ 0 := fun u hu => by
    rcases le_total t₀ u with h | h
    · exact (hdzero u h).le
    · rw [← hdzero t₀ le_rfl]
      exact hdmono hu ht₀ h
  set h₀ : ℝ → ℝ := fun u => if 0 < u then -d u else 0 with hh₀
  have hh₀meas : Measurable h₀ :=
    Measurable.ite measurableSet_Ioi (measurable_derivWithin_Ioi φ).neg measurable_const
  have hh₀nn : ∀ u, 0 ≤ h₀ u := fun u => by
    simp only [hh₀]
    split_ifs with hu
    · exact neg_nonneg.2 (hdle u hu)
    · exact le_rfl
  have hh₀zero : ∀ u, t₀ ≤ u → h₀ u = 0 := fun u hu => by
    simp [hh₀, hdzero u hu]
  have hh₀anti : ∀ u v, 0 < u → u ≤ v → h₀ v ≤ h₀ u := fun u v hu huv => by
    simp only [hh₀, hu, hu.trans_le huv, ↓reduceIte]
    exact neg_le_neg (hdmono hu (hu.trans_le huv) huv)
  set H : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (h₀ u) with hH_def
  have hHmeas : Measurable H := hh₀meas.ennreal_ofReal
  -- `φ(t) = ∫_t^∞ h₀` for `t > 0`.
  have hrep : ∀ t : ℝ, 0 < t → ENNReal.ofReal (φ t) = ∫⁻ u in Ici t, H u := by
    intro t ht
    rcases le_total t₀ t with htt | htt
    · rw [hzero t htt, ENNReal.ofReal_zero]
      refine (setLIntegral_congr_fun measurableSet_Ici fun u hu => ?_).trans lintegral_zero |>.symm
      simp [hH_def, hh₀zero u (htt.trans hu)]
    · have hcont : ContinuousOn φ (Icc t t₀) :=
        (hconv.continuousOn isOpen_Ioi).mono fun u hu => ht.trans_le hu.1
      have hderiv : ∀ x ∈ Ioo t t₀, HasDerivWithinAt φ (d x) (Ioi x) x := fun x hx =>
        hconv.hasDerivWithinAt_rightDeriv_of_mem_interior
          (by rw [interior_Ioi]; exact ht.trans hx.1)
      have hsub : uIcc t t₀ ⊆ Ioi 0 := by
        rw [uIcc_of_le htt]; exact fun u hu => ht.trans_le hu.1
      have hint : IntervalIntegrable d volume t t₀ :=
        (hdmono.mono hsub).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htt hcont hderiv hint
      rw [hzero t₀ le_rfl, zero_sub] at hftc
      have hIoc : IntegrableOn h₀ (Ioc t t₀) := by
        refine (hint.neg.1).congr_fun (fun u hu => ?_) measurableSet_Ioc
        simp [hh₀, ht.trans hu.1]
      have hval : ∫ u in Ioc t t₀, h₀ u = φ t := by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun u => -d u)
          (fun u hu => by simp [hh₀, ht.trans hu.1]), integral_neg,
          ← intervalIntegral.integral_of_le htt, hftc, neg_neg]
      rw [← hval, ofReal_integral_eq_lintegral_ofReal hIoc (ae_of_all _ fun u => hh₀nn u),
        ← Icc_union_Ioi_eq_Ici htt,
        lintegral_union measurableSet_Ioi (Set.disjoint_left.2 fun u hu hu' => by
          simp only [mem_Icc, mem_Ioi] at hu hu'; linarith),
        setLIntegral_congr Ioc_ae_eq_Icc.symm]
      have hz : ∫⁻ u in Ioi t₀, H u = 0 :=
        (setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
          simp [hH_def, hh₀zero u (le_of_lt hu)]).trans lintegral_zero
      rw [hz, add_zero]
  -- Tonelli: `∫ φ dμ = ∫ h₀(u) μ((0, u]) du`.
  have htonelli : ∀ ν : Measure ℝ, (∀ c : ℝ, ν (Ioc 0 c) ≠ ∞) →
      ∫⁻ t in Ioi 0, ENNReal.ofReal (φ t) ∂ν = ∫⁻ u, H u * ν (Ioc 0 u) := by
    intro ν hν
    have : SigmaFinite (ν.restrict (Ioi 0)) := sigmaFinite_restrict_Ioi hν
    have hmeas : Measurable (Function.uncurry fun t u => (Ici t).indicator H u) := by
      have heq : (Function.uncurry fun t u => (Ici t).indicator H u) =
          {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => H p.2) := by
        funext p
        simp [Function.uncurry, indicator_apply]
      rw [heq]
      exact (hHmeas.comp measurable_snd).indicator (measurableSet_le measurable_fst measurable_snd)
    calc ∫⁻ t in Ioi 0, ENNReal.ofReal (φ t) ∂ν
        = ∫⁻ t in Ioi 0, (∫⁻ u, (Ici t).indicator H u) ∂ν := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          rw [hrep t ht, lintegral_indicator measurableSet_Ici]
      _ = ∫⁻ u, ∫⁻ t in Ioi 0, (Ici t).indicator H u ∂ν :=
          lintegral_lintegral_swap (μ := ν.restrict (Ioi 0)) (ν := volume) hmeas.aemeasurable
      _ = ∫⁻ u, H u * ν (Ioc 0 u) := by
          refine lintegral_congr fun u => ?_
          have : (fun t => (Ici t).indicator H u) = (Iic u).indicator (fun _ => H u) := by
            funext t
            simp [indicator_apply]
          rw [this, lintegral_indicator_const measurableSet_Iic,
            Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
  rw [htonelli μ hμ, htonelli μ' hμ']
  -- Layer cake for `h₀`, then the hypothesis on each superlevel set.
  have hlayer : ∀ ν : Measure ℝ, ∫⁻ u, H u * ν (Ioc 0 u) =
      ∫⁻ s, ∫⁻ u in {u | s < h₀ u}, (Ioi (0 : ℝ)).indicator (fun _ => ν (Ioc 0 u)) s := by
    intro ν
    have hF : Measurable fun u : ℝ => ν (Ioc 0 u) :=
      Monotone.measurable fun u v huv => measure_mono (Ioc_subset_Ioc_right huv)
    have hmeas : Measurable (Function.uncurry fun u s =>
        {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < h₀ p.1}.indicator (fun p => ν (Ioc 0 p.1)) (u, s)) := by
      exact (hF.comp measurable_fst).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (hh₀meas.comp measurable_fst)))
    calc ∫⁻ u, H u * ν (Ioc 0 u)
        = ∫⁻ u, ∫⁻ s, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < h₀ p.1}.indicator
            (fun p => ν (Ioc 0 p.1)) (u, s) := by
          refine lintegral_congr fun u => ?_
          have : (fun s => {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < h₀ p.1}.indicator
              (fun p => ν (Ioc 0 p.1)) (u, s)) =
              (Ioo 0 (h₀ u)).indicator (fun _ => ν (Ioc 0 u)) := by
            funext s
            simp [indicator_apply]
          rw [this, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero,
            mul_comm]
      _ = ∫⁻ s, ∫⁻ u, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < h₀ p.1}.indicator
            (fun p => ν (Ioc 0 p.1)) (u, s) := lintegral_lintegral_swap hmeas.aemeasurable
      _ = ∫⁻ s, ∫⁻ u in {u | s < h₀ u}, (Ioi (0 : ℝ)).indicator (fun _ => ν (Ioc 0 u)) s := by
          refine lintegral_congr fun s => ?_
          rw [← lintegral_indicator (measurableSet_lt measurable_const hh₀meas)]
          refine lintegral_congr fun u => ?_
          by_cases hs : 0 < s <;> simp [indicator_apply, hs]
  rw [hlayer μ, hlayer μ']
  refine lintegral_mono fun s => ?_
  by_cases hs : 0 < s
  swap
  · simp [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]
  simp only [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
  set S := {u | s < h₀ u} with hS
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]
    simp
  have hSpos : ∀ u ∈ S, 0 < u := fun u hu => by
    by_contra hneg
    have : h₀ u = 0 := by simp [hh₀, hneg]
    exact absurd (show s < h₀ u from hu) (by rw [this]; exact not_lt.2 hs.le)
  have hSbdd : BddAbove S := ⟨t₀, fun u hu => by
    by_contra hlt
    have : h₀ u = 0 := hh₀zero u (le_of_lt (not_le.1 hlt))
    exact absurd (show s < h₀ u from hu) (by rw [this]; exact not_lt.2 hs.le)⟩
  set c := sSup S
  have h2 : S ⊆ Ioc 0 c := fun u hu => ⟨hSpos u hu, le_csSup hSbdd hu⟩
  have h1 : Ioo 0 c ⊆ S := fun u hu => by
    obtain ⟨v, hv, huv⟩ := exists_lt_of_lt_csSup hne hu.2
    exact lt_of_lt_of_le hv (hh₀anti u v hu.1 huv.le)
  have hc : 0 ≤ c := (hSpos _ hne.some_mem).le.trans (le_csSup hSbdd hne.some_mem)
  exact setLIntegral_le_of_Ioo_subset_of_subset_Ioc h1 h2 (hH c hc)

end MetaMathlibExt
