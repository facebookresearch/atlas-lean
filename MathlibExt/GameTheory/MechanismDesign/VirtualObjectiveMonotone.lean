/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveIntegral
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral

@[expose] public section

/-! # Monotonicity of the virtual objective in each revenue curve

For a continuous concave revenue curve `r` on `[0, 1]`, let `Φ` have the virtual-value law
`virtualLaw r`. Raising one buyer's curve pointwise does not lower the virtual objective
`∑ᵢ rᵢ(0) + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) dx` of independent buyers. This is the
monotonicity the source uses when it raises a buyer's curve and concludes that the optimal revenue
does not decrease (first-order stochastic dominance); here it is proved for the virtual objective
directly, without Fact 1.

* `add_setIntegral_virtualLaw_real_Ici_eq_sub` (threshold identity): for `y ∈ ℝ` and a maximizer
  `q` of `r(x) - y x` on `[0, 1]`, `r(0) + ∫_{(y,∞)} Pr[Φ ≥ x] dx = r(q) - y q`. It is proved by
  applying the virtual-tail integral identity to `r - y·id`. Main Lemma 4 gives an identity for a
  regular distribution and a nonnegative threshold. Here the threshold is any real number and
  the right side is expressed at a maximizer of the tilted curve;
* `add_setIntegral_virtualLaw_real_Ici_mono`: for curves `r ≤ s` on `[0, 1]`, the left side is
  larger for `s`, at every threshold `y`;
* `add_integral_mul_virtualLaw_real_Ici_mono`: for a monotone weight `P` with values in `[0, 1]`,
  `r(0) + ∫_{(0,∞)} P(x) Pr[Φ ≥ x] dx` is monotone under `r ≤ s` (a layer-cake decomposition over
  the levels of `P` reduces it to the threshold identity);
* `sum_add_integral_virtualLaw_le_update`: replacing buyer `k`'s curve by a pointwise larger
  continuous concave curve does not lower the virtual objective.

Continuity and concavity on `[0, 1]` are assumed for every curve involved; the domination is
pointwise on `[0, 1]`. Nothing is claimed about optimal revenue itself.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Main Lemma 4 and the Case I.1 reduction of §4.3.
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- The tail `x ↦ Pr[Φ ≥ x]` of a curve's virtual law. -/
private noncomputable def vTail (r : ℝ → ℝ) (x : ℝ) : ℝ := (virtualLaw r).real (Ici x)

private lemma vTail_mem (r : ℝ → ℝ) (x : ℝ) : vTail r x ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

private lemma measurable_vTail (r : ℝ → ℝ) : Measurable (vTail r) := by
  have h : Antitone (vTail r) := fun x y hxy => measureReal_mono (Ici_subset_Ici.mpr hxy)
  exact h.measurable

/-- The virtual objective with a special mass `r₀`. -/
private noncomputable def vObj {n : ℕ} (r₀ : ℝ) (r : Fin n → ℝ → ℝ) : ℝ :=
  r₀ + ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - vTail (r i) x))

private theorem prod_sub_prod_le_sum : ∀ {n : ℕ} (x y : Fin n → ℝ), (∀ i, 0 ≤ y i) →
    (∀ i, y i ≤ x i) → (∀ i, x i ≤ 1) → ∏ i, x i - ∏ i, y i ≤ ∑ i, (x i - y i)
  | 0, _, _, _, _, _ => by simp
  | n + 1, x, y, hy, hyx, hx1 => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := prod_sub_prod_le_sum (fun i => x i.succ) (fun i => y i.succ) (fun i => hy _)
      (fun i => hyx _) (fun i => hx1 _)
    have hX : ∏ i : Fin n, x i.succ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hy _).trans (hyx _)) (fun i _ => hx1 _)
    have hY : 0 ≤ ∏ i : Fin n, y i.succ := Finset.prod_nonneg fun i _ => hy _
    have h0 := hy 0
    have h01 := hyx 0
    have hx0 := hx1 0
    have hS : 0 ≤ ∑ i : Fin n, (x i.succ - y i.succ) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hyx _)
    have e : x 0 * ∏ i : Fin n, x i.succ - y 0 * ∏ i : Fin n, y i.succ =
        (x 0 - y 0) * ∏ i : Fin n, x i.succ +
          y 0 * (∏ i : Fin n, x i.succ - ∏ i : Fin n, y i.succ) := by
      ring
    have h1 := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr h01)
    have h2 := mul_le_mul_of_nonneg_left ih h0
    have h3 : y 0 * ∑ i : Fin n, (x i.succ - y i.succ) ≤ ∑ i : Fin n, (x i.succ - y i.succ) := by
      nlinarith
    linarith

variable {r : ℝ → ℝ}

/-! ## The threshold identity -/

/-- Subtracting the line `y q` lowers the right slope by `y` at interior quantiles. -/
private theorem rightSlope_sub_linear (hr : ConcaveOn ℝ (Icc 0 1) r) (y : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    rightSlope (fun q => r q - y * q) u = rightSlope r u - y := by
  have h := SingleItemPricing.hasDerivWithinAt_rightSlope
    (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) hu
  have h2 : HasDerivWithinAt (fun q => r q - y * q) (rightSlope r u - y * 1) (Ioi u) u :=
    h.sub ((hasDerivWithinAt_id u (Ioi u)).const_mul y)
  rw [mul_one] at h2
  exact h2.derivWithin (uniqueDiffWithinAt_Ioi u)

/-- Subtracting a line keeps a curve concave on `[0, 1]`. -/
private theorem concaveOn_sub_linear (hr : ConcaveOn ℝ (Icc 0 1) r) (y : ℝ) :
    ConcaveOn ℝ (Icc 0 1) (fun q => r q - y * q) :=
  ⟨convex_Icc 0 1, fun a ha b hb s t hs ht hst => by
    have h := hr.2 ha hb hs ht hst
    simp only [smul_eq_mul] at h ⊢
    have e : s * (y * a) + t * (y * b) = y * (s * a + t * b) := by ring
    nlinarith⟩

private lemma virtualQuantile_sub_linear (hr : ConcaveOn ℝ (Icc 0 1) r) (y x : ℝ) :
    virtualQuantile (fun q => r q - y * q) x = virtualQuantile r (x + y) := by
  unfold virtualQuantile virtualSet
  congr 2
  ext u
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hu, h⟩; rw [rightSlope_sub_linear hr y hu] at h; exact ⟨hu, by linarith⟩
  · rintro ⟨hu, h⟩; rw [rightSlope_sub_linear hr y hu]; exact ⟨hu, by linarith⟩

private lemma setIntegral_Ioi_shift (f : ℝ → ℝ) (y : ℝ) :
    ∫ x in Ioi (0 : ℝ), f (x + y) = ∫ x in Ioi y, f x := by
  have hemb : MeasurableEmbedding (fun x : ℝ => x + y) := measurableEmbedding_addRight y
  have hmap : Measure.map (fun x : ℝ => x + y) volume = volume := map_add_right_eq_self volume y
  conv_rhs => rw [← hmap]
  rw [hemb.setIntegral_map]
  congr 1
  ext x; simp

/-- `r(0) + ∫_{(y,∞)} Pr[Φ ≥ x] dx = r(q) - y q` for a maximizer `q` of `r - y·id`, any `y`. -/
private theorem threshold_identity (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    {y : ℝ}
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x - y * x ≤ r q - y * q) :
    r 0 + ∫ x in Ioi y, vTail r x = r q - y * q := by
  have hs := concaveOn_sub_linear hr y
  have hsc : ContinuousOn (fun q => r q - y * q) (Icc 0 1) :=
    hc.sub (continuousOn_const.mul continuousOn_id)
  have h := add_integral_virtualLaw_real_Ici_eq hs hsc hq hmax
  simp only [mul_zero, sub_zero] at h
  rw [← h, ← setIntegral_Ioi_shift]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [vTail]
  rw [virtualLaw_real_Ici hr, virtualLaw_real_Ici hs, virtualQuantile_sub_linear hr]

/-- A continuous curve minus a line attains its maximum on `[0, 1]`. -/
private theorem exists_maximizer_sub_linear (hc : ContinuousOn r (Icc 0 1)) (y : ℝ) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, r x - y * x ≤ r q - y * q := by
  obtain ⟨q, hq, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hc.sub (continuousOn_const.mul continuousOn_id) : ContinuousOn (fun x => r x - y * x) _)
  exact ⟨q, hq, fun x hx => hm hx⟩

/-- The threshold quantity is monotone under pointwise domination. -/
private theorem threshold_mono {s : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1))
    (hs : ConcaveOn ℝ (Icc 0 1) s) (hsc : ContinuousOn s (Icc 0 1))
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ s q) (y : ℝ) :
    r 0 + ∫ x in Ioi y, vTail r x ≤ s 0 + ∫ x in Ioi y, vTail s x := by
  obtain ⟨q, hq, hmax⟩ := exists_maximizer_sub_linear hc y
  obtain ⟨q', hq', hmax'⟩ := exists_maximizer_sub_linear hsc y
  rw [threshold_identity hr hc hq hmax, threshold_identity hs hsc hq' hmax']
  linarith [hle q hq, hmax' q hq]

/-! ## Mixtures over the levels of a monotone weight -/

/-- The level sets of a monotone weight on `(0, ∞)` are empty or upper intervals. -/
private lemma level_set {P : ℝ → ℝ} (hP : Monotone P) (t : ℝ) :
    {x | 0 < x ∧ t < P x} = ∅ ∨ ∃ y, 0 ≤ y ∧ Ioi y ⊆ {x | 0 < x ∧ t < P x} ∧
      {x | 0 < x ∧ t < P x} ⊆ Ici y := by
  rcases eq_empty_or_nonempty {x | 0 < x ∧ t < P x} with h | hne
  · exact Or.inl h
  · right
    have hbdd : BddBelow {x | 0 < x ∧ t < P x} := ⟨0, fun x hx => hx.1.le⟩
    refine ⟨sInf {x | 0 < x ∧ t < P x}, le_csInf hne fun x hx => hx.1.le, fun x hx => ?_,
      fun x hx => csInf_le hbdd hx⟩
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hx
    exact ⟨lt_trans ha.1 hax, lt_of_lt_of_le ha.2 (hP hax.le)⟩

private lemma integral_level_set (T : ℝ → ℝ) {P : ℝ → ℝ} (hP : Monotone P) (t : ℝ) :
    (∫ x in Ioi (0 : ℝ), {x | t < P x}.indicator T x = 0) ∨
      ∃ y, 0 ≤ y ∧ ∫ x in Ioi (0 : ℝ), {x | t < P x}.indicator T x = ∫ x in Ioi y, T x := by
  have hm : MeasurableSet {x : ℝ | t < P x} := measurableSet_lt measurable_const hP.measurable
  rw [setIntegral_indicator hm]
  have hset : Ioi (0 : ℝ) ∩ {x : ℝ | t < P x} = {x | 0 < x ∧ t < P x} := rfl
  rw [hset]
  rcases level_set hP t with h | ⟨y, hy0, h1, h2⟩
  · left; rw [h]; simp
  · right
    refine ⟨y, hy0, setIntegral_congr_set ?_⟩
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (t := {y}) (fun x hx => ?_) (by simp)
      have h3 : y ≤ x := h2 hx.1
      have h4 : ¬ y < x := hx.2
      exact le_antisymm (not_lt.mp h4) h3
    · rw [sdiff_eq_empty.mpr h1, measure_empty]

/-- Layer cake over the levels of `P`. -/
private lemma integral_mul_eq_level (P T : ℝ → ℝ) (hP : Monotone P)
    (hP01 : ∀ x, P x ∈ Icc (0 : ℝ) 1)
    (hT : IntegrableOn T (Ioi 0)) (hTm : Measurable T) :
    ∫ x in Ioi (0 : ℝ), P x * T x =
      ∫ t in Ioo (0 : ℝ) 1, ∫ x in Ioi (0 : ℝ), {x | t < P x}.indicator T x := by
  set f : ℝ → ℝ → ℝ := fun x t => if t < P x then T x else 0 with hf
  have hinner : ∀ x, ∫ t in Ioo (0 : ℝ) 1, f x t = P x * T x := by
    intro x
    have hset : {t : ℝ | t < P x} ∩ Ioo 0 1 = Ioo 0 (P x) := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_of_lt_of_le h2 (hP01 x).2⟩
    have : (fun t => f x t) = {t : ℝ | t < P x}.indicator (fun _ => T x) := by
      funext t; simp only [hf, indicator, mem_ofPred_eq]
    have hms : MeasurableSet {t : ℝ | t < P x} := measurableSet_Iio
    rw [this, integral_indicator hms, Measure.restrict_restrict hms, hset,
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (hP01 x).1]
  have hm : Measurable (Function.uncurry f) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 < P p.1} :=
      measurableSet_lt measurable_snd (hP.measurable.comp measurable_fst)
    have : Function.uncurry f = {p : ℝ × ℝ | p.2 < P p.1}.indicator (fun p => T p.1) := by
      funext p; simp only [Function.uncurry, hf, indicator, mem_ofPred_eq]
    rw [this]; exact (hTm.comp measurable_fst).indicator hs
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => ‖T p.1‖ * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      hT.norm.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hf, mul_one]
    split_ifs <;> simp
  have hswap := integral_integral_swap hint
  calc ∫ x in Ioi (0 : ℝ), P x * T x = ∫ x in Ioi (0 : ℝ), ∫ t in Ioo (0 : ℝ) 1, f x t := by
        simp only [hinner]
    _ = ∫ t in Ioo (0 : ℝ) 1, ∫ x in Ioi (0 : ℝ), f x t := hswap
    _ = _ := rfl

private lemma integrable_level (P T : ℝ → ℝ) (hP : Monotone P)
    (hT : IntegrableOn T (Ioi 0)) (hTm : Measurable T) :
    IntegrableOn (fun t => ∫ x in Ioi (0 : ℝ), {x | t < P x}.indicator T x) (Ioo 0 1) := by
  set f : ℝ × ℝ → ℝ := fun p => if p.2 < P p.1 then T p.1 else 0 with hf
  have hm : Measurable f := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 < P p.1} :=
      measurableSet_lt measurable_snd (hP.measurable.comp measurable_fst)
    have : f = {p : ℝ × ℝ | p.2 < P p.1}.indicator (fun p => T p.1) := by
      funext p; simp only [hf, indicator, mem_ofPred_eq]
    rw [this]; exact (hTm.comp measurable_fst).indicator hs
  have hint : Integrable f
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => ‖T p.1‖ * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      hT.norm.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [hf, mul_one]
    split_ifs
    · exact le_rfl
    · simp
  have := hint.integral_prod_right
  refine this.congr (Eventually.of_forall fun t => ?_)
  simp only [hf, indicator, mem_ofPred_eq]

/-- **Monotonicity of a mixed threshold functional.** -/
private theorem mixture_mono {s : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1))
    (hs : ConcaveOn ℝ (Icc 0 1) s) (hsc : ContinuousOn s (Icc 0 1))
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ s q) {P : ℝ → ℝ} (hP : Monotone P)
    (hP01 : ∀ x, P x ∈ Icc (0 : ℝ) 1) :
    r 0 + ∫ x in Ioi 0, P x * vTail r x ≤ s 0 + ∫ x in Ioi 0, P x * vTail s x := by
  have hTr : IntegrableOn (vTail r) (Ioi 0) := integrableOn_virtualLaw_real_Ici hr hc
  have hTs : IntegrableOn (vTail s) (Ioi 0) := integrableOn_virtualLaw_real_Ici hs hsc
  rw [integral_mul_eq_level P _ hP hP01 hTr (measurable_vTail r),
    integral_mul_eq_level P _ hP hP01 hTs (measurable_vTail s)]
  have hir := integrable_level P _ hP hTr (measurable_vTail r)
  have his := integrable_level P _ hP hTs (measurable_vTail s)
  have hvol : (volume (Ioo (0 : ℝ) 1)).toReal = 1 := by simp [Real.volume_Ioo]
  have e : ∀ (c : ℝ) (g : ℝ → ℝ), IntegrableOn g (Ioo 0 1) →
      c + ∫ t in Ioo (0 : ℝ) 1, g t = ∫ t in Ioo (0 : ℝ) 1, (c + g t) := by
    intro c g hg
    rw [integral_add (integrableOn_const (by simp [Real.volume_Ioo])) hg, setIntegral_const,
      smul_eq_mul, measureReal_def, hvol, one_mul]
  rw [e _ _ hir, e _ _ his]
  refine setIntegral_mono_on ((integrableOn_const (by simp [Real.volume_Ioo])).add hir)
    ((integrableOn_const (by simp [Real.volume_Ioo])).add his) measurableSet_Ioo fun t _ => ?_
  rcases integral_level_set (vTail r) hP t with h | ⟨y, hy0, hy⟩
  · rcases integral_level_set (vTail s) hP t with h' | ⟨y', hy0', hy'⟩
    · rw [h, h']; linarith [hle 0 ⟨le_rfl, zero_le_one⟩]
    · -- the level set is empty for `s` iff it is empty for `r`; both cases use only `P`
      have hm : MeasurableSet {x : ℝ | t < P x} := measurableSet_lt measurable_const hP.measurable
      rcases level_set hP t with he | ⟨z, hz0, hz1, hz2⟩
      · have : ∫ x in Ioi (0 : ℝ), {x | t < P x}.indicator (vTail s) x = 0 := by
          rw [setIntegral_indicator hm]
          have : Ioi (0 : ℝ) ∩ {x : ℝ | t < P x} = {x | 0 < x ∧ t < P x} := rfl
          rw [this, he]; simp
        rw [h, this]; linarith [hle 0 ⟨le_rfl, zero_le_one⟩]
      · have key : ∀ T : ℝ → ℝ, ∫ x in Ioi (0 : ℝ), {x | t < P x}.indicator T x =
            ∫ x in Ioi z, T x := by
          intro T
          rw [setIntegral_indicator hm]
          have : Ioi (0 : ℝ) ∩ {x : ℝ | t < P x} = {x | 0 < x ∧ t < P x} := rfl
          rw [this]
          refine setIntegral_congr_set ?_
          rw [ae_eq_set]
          constructor
          · refine measure_mono_null (t := {z}) (fun x hx => ?_) (by simp)
            have h3 : z ≤ x := hz2 hx.1
            have h4 : ¬ z < x := hx.2
            exact le_antisymm (not_lt.mp h4) h3
          · rw [sdiff_eq_empty.mpr hz1, measure_empty]
        rw [key, key]; exact threshold_mono hr hc hs hsc hle z
  · have hm : MeasurableSet {x : ℝ | t < P x} := measurableSet_lt measurable_const hP.measurable
    rcases level_set hP t with he | ⟨z, hz0, hz1, hz2⟩
    · have k0 : ∀ T : ℝ → ℝ, ∫ x in Ioi (0 : ℝ), {x | t < P x}.indicator T x = 0 := by
        intro T
        rw [setIntegral_indicator hm]
        have : Ioi (0 : ℝ) ∩ {x : ℝ | t < P x} = {x | 0 < x ∧ t < P x} := rfl
        rw [this, he]; simp
      rw [k0, k0]; linarith [hle 0 ⟨le_rfl, zero_le_one⟩]
    · have key : ∀ T : ℝ → ℝ, ∫ x in Ioi (0 : ℝ), {x | t < P x}.indicator T x =
          ∫ x in Ioi z, T x := by
        intro T
        rw [setIntegral_indicator hm]
        have : Ioi (0 : ℝ) ∩ {x : ℝ | t < P x} = {x | 0 < x ∧ t < P x} := rfl
        rw [this]
        refine setIntegral_congr_set ?_
        rw [ae_eq_set]
        constructor
        · refine measure_mono_null (t := {z}) (fun x hx => ?_) (by simp)
          have h3 : z ≤ x := hz2 hx.1
          have h4 : ¬ z < x := hx.2
          exact le_antisymm (not_lt.mp h4) h3
        · rw [sdiff_eq_empty.mpr hz1, measure_empty]
      rw [key, key]; exact threshold_mono hr hc hs hsc hle z

/-! ## The virtual objective -/

/-- Splitting the product at buyer `k`. -/
private lemma objective_split {n : ℕ} (T : Fin n → ℝ → ℝ) (k : Fin n) (x : ℝ) :
    1 - ∏ i, (1 - T i x) = (1 - ∏ i ∈ Finset.univ.erase k, (1 - T i x)) +
      (∏ i ∈ Finset.univ.erase k, (1 - T i x)) * T k x := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]; ring

/-- **The virtual objective is monotone in each curve.** Replacing buyer `k`'s continuous concave
curve by a pointwise larger continuous concave curve does not lower `Ψ`. -/
private theorem vObj_mono {n : ℕ} {r : Fin n → ℝ → ℝ} (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i))
    (hc : ∀ i, ContinuousOn (r i) (Icc 0 1)) (k : Fin n) {s : ℝ → ℝ}
    (hs : ConcaveOn ℝ (Icc 0 1) s) (hsc : ContinuousOn s (Icc 0 1))
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r k q ≤ s q) (r₀ : ℝ) :
    vObj r₀ r ≤ vObj r₀ (Function.update r k s) := by
  set r' := Function.update r k s
  have hr'k : r' k = s := Function.update_self k s r
  have hr'i : ∀ i ∈ Finset.univ.erase k, r' i = r i := fun i hi =>
    Function.update_of_ne (Finset.ne_of_mem_erase hi) s r
  set P : ℝ → ℝ := fun x => ∏ i ∈ Finset.univ.erase k, (1 - vTail (r i) x)
  have hPmono : Monotone P := by
    intro x y hxy
    refine Finset.prod_le_prod₀ (fun i _ => by linarith [(vTail_mem (r i) x).2]) fun i _ => ?_
    have : vTail (r i) y ≤ vTail (r i) x := measureReal_mono (Ici_subset_Ici.mpr hxy)
    linarith
  have hP01 : ∀ x, P x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Finset.prod_nonneg fun i _ => by linarith [(vTail_mem (r i) x).2],
      Finset.prod_le_one₀ (fun i _ => by linarith [(vTail_mem (r i) x).2])
        (fun i _ => by linarith [(vTail_mem (r i) x).1])⟩
  have hPm : Measurable P := hPmono.measurable
  have hTi : ∀ i, IntegrableOn (vTail (r i)) (Ioi 0) := fun i =>
    integrableOn_virtualLaw_real_Ici (hr i) (hc i)
  have hTs : IntegrableOn (vTail s) (Ioi 0) := integrableOn_virtualLaw_real_Ici hs hsc
  -- `1 - P` is integrable
  have h1P : IntegrableOn (fun x => 1 - P x) (Ioi 0) := by
    refine (integrable_finsetSum Finset.univ fun i _ => hTi i).mono'
      (measurable_const.sub hPm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hfull := prod_sub_prod_le_sum (fun _ => (1 : ℝ)) (fun i => 1 - vTail (r i) x)
      (fun i => by linarith [(vTail_mem (r i) x).2]) (fun i => by linarith [(vTail_mem (r i) x).1])
      (fun _ => le_rfl)
    simp only [Finset.prod_const_one, sub_sub_cancel] at hfull
    have hsplit : ∏ i, (1 - vTail (r i) x) = (1 - vTail (r k) x) * P x :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
    have hPle : (1 - vTail (r k) x) * P x ≤ P x := by
      have := mul_nonneg (vTail_mem (r k) x).1 (hP01 x).1
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hP01 x).2])]
    rw [hsplit] at hfull
    linarith
  have hPT : ∀ T : ℝ → ℝ, IntegrableOn T (Ioi 0) → IntegrableOn (fun x => P x * T x) (Ioi 0) := by
    intro T hT
    refine hT.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact hPm.aestronglyMeasurable.mul hT.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hP01 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hP01 x).2
  have hobj : ∀ (q : Fin n → ℝ → ℝ), (∀ i ∈ Finset.univ.erase k, q i = r i) →
      IntegrableOn (vTail (q k)) (Ioi 0) →
      vObj r₀ q = r₀ + ∑ i ∈ Finset.univ.erase k, r i 0 + (∫ x in Ioi 0, (1 - P x)) +
        (q k 0 + ∫ x in Ioi 0, P x * vTail (q k) x) := by
    intro q hq hTq
    unfold vObj
    have hsum : ∑ i, q i 0 = q k 0 + ∑ i ∈ Finset.univ.erase k, r i 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hq i hi]
    have hint : ∫ x in Ioi 0, (1 - ∏ i, (1 - vTail (q i) x)) =
        (∫ x in Ioi 0, (1 - P x)) + ∫ x in Ioi 0, P x * vTail (q k) x := by
      rw [← integral_add h1P (hPT _ hTq)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [objective_split (fun i => vTail (q i)) k x]
      congr 2
      · exact Finset.prod_congr rfl fun i hi => by rw [hq i hi]
      · exact Finset.prod_congr rfl fun i hi => by rw [hq i hi]
    rw [hsum, hint]; ring
  rw [hobj r (fun _ _ => rfl) (hTi k), hobj r' hr'i (by rw [hr'k]; exact hTs), hr'k]
  have := mixture_mono (hr k) (hc k) hs hsc hle hPmono hP01
  linarith

/-! ## Statements on the virtual law -/

/-- **Threshold identity.** For a continuous concave curve `r` on `[0, 1]`, a real threshold `y` and
any maximizer `q ∈ [0, 1]` of `x ↦ r(x) - y x` on `[0, 1]`,
`r(0) + ∫_{(y,∞)} Pr[Φ ≥ x] dx = r(q) - y q` for `Φ` with law `virtualLaw r`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1. Main Lemma 4 (Appendix A) states, for a
regular distribution `Fᵢ` and every `p ≥ 0`,
`rᵢ(0) + ∫_p^∞ (1 - Dᵢ(x)) dx = (Φᵢ⁻¹(p⁺) - p) · (1 - Dᵢ(p⁺))`, where
`Φᵢ⁻¹(p) = max {x ∈ (0, ∞] : Φᵢ(x) ≤ p}`, `Dᵢ(p) = Fᵢ(Φᵢ⁻¹(p))` and `g(p⁺)` is the right limit of
`g` at `p`. Its proof writes the right side as `rᵢ(t) - p t` at `t = 1 - Dᵢ(p⁺)`.
On a nontrivial maximal interval of quantiles of slope `p`, `t` is the left end of that plateau.

Derived here through the tilted curve `r - y·id`: the threshold may be negative, the curve is any
continuous concave curve, and the right side is evaluated at any maximizer of `r(x) - y x`. Every
point of such an interval of slope `y` is a maximizer and gives the same value, so at a plateau the
choice of maximizer does not matter. -/
theorem add_setIntegral_virtualLaw_real_Ici_eq_sub (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) {y q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x - y * x ≤ r q - y * q) :
    r 0 + ∫ x in Ioi y, (virtualLaw r).real (Ici x) = r q - y * q :=
  threshold_identity hr hc hq hmax

/-- **Monotonicity at a threshold.** For continuous concave curves `r ≤ s` on `[0, 1]` and every
real `y`, `r(0) + ∫_{(y,∞)} Pr[Φ_r ≥ x] dx ≤ s(0) + ∫_{(y,∞)} Pr[Φ_s ≥ x] dx`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1. Main Lemma 4 (Appendix A) states, for a
regular distribution `Fᵢ` and every `p ≥ 0`,
`rᵢ(0) + ∫_p^∞ (1 - Dᵢ(x)) dx = (Φᵢ⁻¹(p⁺) - p) · (1 - Dᵢ(p⁺))`, where
`Φᵢ⁻¹(p) = max {x ∈ (0, ∞] : Φᵢ(x) ≤ p}`, `Dᵢ(p) = Fᵢ(Φᵢ⁻¹(p))` and `g(p⁺)` is the right limit of
`g` at `p`. It compares no two curves.

Derived here from the threshold identity: each side is the maximum of `x ↦ r(x) - y x`, resp.
`x ↦ s(x) - y x`, on `[0, 1]`, and that maximum grows with the curve. The threshold may be negative.
-/
theorem add_setIntegral_virtualLaw_real_Ici_mono {s : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hs : ConcaveOn ℝ (Icc 0 1) s)
    (hsc : ContinuousOn s (Icc 0 1)) (hle : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ s q) (y : ℝ) :
    r 0 + ∫ x in Ioi y, (virtualLaw r).real (Ici x) ≤
      s 0 + ∫ x in Ioi y, (virtualLaw s).real (Ici x) :=
  threshold_mono hr hc hs hsc hle y

/-- **Monotonicity of a weighted tail integral.** For continuous concave curves `r ≤ s` on `[0, 1]`
and a nondecreasing weight `P` with values in `[0, 1]`,
`r(0) + ∫_{(0,∞)} P(x) Pr[Φ_r ≥ x] dx ≤ s(0) + ∫_{(0,∞)} P(x) Pr[Φ_s ≥ x] dx`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1, raises one buyer's revenue
curve pointwise and uses that the new value distribution stochastically dominates the old one, so
the optimal revenue cannot decrease; it states no weighted inequality. Main Lemma 4 (Appendix A)
states, for a regular distribution `Fᵢ` and every `p ≥ 0`,
`rᵢ(0) + ∫_p^∞ (1 - Dᵢ(x)) dx = (Φᵢ⁻¹(p⁺) - p) · (1 - Dᵢ(p⁺))`, where
`Φᵢ⁻¹(p) = max {x ∈ (0, ∞] : Φᵢ(x) ≤ p}`, `Dᵢ(p) = Fᵢ(Φᵢ⁻¹(p))` and `g(p⁺)` is the right limit of
`g` at `p`.

Derived here: the inequality for an arbitrary nondecreasing weight with values in `[0, 1]` follows
by integrating the threshold comparison over the levels of `P`. -/
theorem add_integral_mul_virtualLaw_real_Ici_mono {s : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hs : ConcaveOn ℝ (Icc 0 1) s)
    (hsc : ContinuousOn s (Icc 0 1)) (hle : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ s q) {P : ℝ → ℝ}
    (hP : Monotone P) (hP01 : ∀ x, P x ∈ Icc (0 : ℝ) 1) :
    r 0 + ∫ x in Ioi 0, P x * (virtualLaw r).real (Ici x) ≤
      s 0 + ∫ x in Ioi 0, P x * (virtualLaw s).real (Ici x) :=
  mixture_mono hr hc hs hsc hle hP hP01

/-- **The virtual objective is monotone in each curve.** In a finite family, let every `rᵢ` be
continuous and concave
on `[0, 1]`, and let `s` be continuous and concave on `[0, 1]` with `r_k ≤ s` there. Replacing
`r_k` by `s` does not lower `∑ᵢ rᵢ(0) + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) dx`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3 (Case I.1), where the raised curve
is argued not to lower the optimal revenue. -/
theorem sum_add_integral_virtualLaw_le_update {n : ℕ} {r : Fin n → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1)) (k : Fin n)
    {s : ℝ → ℝ} (hs : ConcaveOn ℝ (Icc 0 1) s) (hsc : ContinuousOn s (Icc 0 1))
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, r k q ≤ s q) :
    ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (r i)).real (Ici x))) ≤
      ∑ i, Function.update r k s i 0 +
        ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (Function.update r k s i)).real (Ici x))) := by
  have h := vObj_mono hr hc k hs hsc hle 0
  simp only [vObj, vTail, zero_add] at h
  exact h

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
