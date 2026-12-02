/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Quantile

/-!
# The distributional transform

Let `m` be a measure on `ℝ`. Its modified distribution function is
`F(x, θ) = m((-∞, x)) + θ · m({x})`, with the masses read as real numbers (`Measure.real`). If
`X` is a real random variable with law `m` and `Θ` is uniform on `[0, 1]` and independent of
`X`, the distributional transform of `X` is `F(X, Θ)`. It is uniform on `[0, 1]` whatever the law
of `X`, atoms included (Rüschendorf 2009, Proposition 2.1). We realise `Θ` on the product of the
underlying probability space with `[0, 1]` (`unitInterval`, with Lebesgue measure `volume`).

## Main definitions

* `distribTransform m x θ = m.real (Iio x) + θ * m.real {x}`: the modified distribution function
  of a measure `m` on `ℝ`.

## Main results

* `hasLaw_distribTransform`: for a probability measure `μ` on `Ω` and an almost everywhere
  measurable `X : Ω → ℝ`, the random variable `(ω, θ) ↦ distribTransform (μ.map X) (X ω) θ` on
  `Ω × [0, 1]`, under `μ.prod volume`, has the uniform law `volume.restrict (Icc 0 1)`.
* `map_distribTransform_prod`: the same statement for the law itself: for a probability measure
  `m` on `ℝ`, `(x, θ) ↦ distribTransform m x θ` maps `m.prod volume` on `ℝ × [0, 1]` to
  `volume.restrict (Icc 0 1)`.
* `distribTransform_nonneg`: `0 ≤ distribTransform m x θ` for `0 ≤ θ`.
* `distribTransform_le_cdf`: `distribTransform m x θ ≤ cdf m x` for a probability measure `m`
  and `θ ≤ 1`.

## References

* L. Rüschendorf, *On the distributional transform, Sklar's theorem, and the empirical copula
  process*, J. Statist. Plann. Inference 139 (2009), 3921–3927, Eq. (2)–(3) and
  Proposition 2.1.
-/

@[expose] public section

namespace MathlibExt.Probability

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

/-- **Distributional transform.** For a measure $m$ on $\mathbb{R}$, the modified distribution
function is $F_m(x, \theta) = m((-\infty, x)) + \theta \cdot m(\{x\})$, the masses read as real
numbers (`Measure.real`). The distributional transform of a real random variable $X$ with law
$m$ is $F_m(X, \Theta)$ for a random variable $\Theta$ uniform on $[0, 1]$ and independent of
$X$ (Rüschendorf 2009, Eq. (2)–(3)). -/
noncomputable def distribTransform (m : Measure ℝ) (x θ : ℝ) : ℝ :=
  m.real (Iio x) + θ * m.real {x}

theorem distribTransform_nonneg (m : Measure ℝ) (x : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ distribTransform m x θ :=
  add_nonneg measureReal_nonneg (mul_nonneg hθ measureReal_nonneg)

-- The mass of `(-∞, x]` splits as the mass below `x` plus the atom at `x`.
private theorem measureReal_Iic_eq (m : Measure ℝ) [IsFiniteMeasure m] (x : ℝ) :
    m.real (Iic x) = m.real (Iio x) + m.real {x} := by
  rw [← Iio_union_right,
    measureReal_union (disjoint_singleton_right.2 (lt_irrefl x)) (measurableSet_singleton x)]

theorem distribTransform_le_cdf (m : Measure ℝ) [IsProbabilityMeasure m] (x : ℝ) {θ : ℝ}
    (hθ : θ ≤ 1) : distribTransform m x θ ≤ cdf m x := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_Iic_eq, distribTransform]
  gcongr
  exact mul_le_of_le_one_left measureReal_nonneg hθ

theorem measurable_distribTransform (m : Measure ℝ) [IsFiniteMeasure m] :
    Measurable fun q : ℝ × ℝ => distribTransform m q.1 q.2 := by
  have ha : Measurable fun x : ℝ => m.real (Iio x) :=
    Monotone.measurable fun x y hxy => measureReal_mono (Iio_subset_Iio hxy)
  have hc : Measurable fun x : ℝ => m.real (Iic x) :=
    Monotone.measurable fun x y hxy => measureReal_mono (Iic_subset_Iic.2 hxy)
  have hb : Measurable fun x : ℝ => m.real {x} := by
    have h : (fun x : ℝ => m.real {x}) = fun x => m.real (Iic x) - m.real (Iio x) := by
      funext x
      rw [measureReal_Iic_eq]
      ring
    rw [h]
    exact hc.sub ha
  exact (ha.comp measurable_fst).add (measurable_snd.mul (hb.comp measurable_fst))

-- For `u ∈ (0, 1)`, with `x₀` the `u`-quantile, the transform is below `u` exactly for `x < x₀`,
-- and for `x = x₀` when `θ` is small enough; that set has mass `u`.
private theorem measure_distribTransform_lt (m : Measure ℝ) [IsProbabilityMeasure m] {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (m.prod (volume : Measure I)) {q | distribTransform m q.1 q.2 < u} = ENNReal.ofReal u := by
  set x₀ := cdfQuantile m u with hx₀
  have hlt (x : ℝ) : x < x₀ ↔ cdf m x < u := by
    rw [← not_le, ← not_le, cdfQuantile_le_iff m hu]
  have hux₀ : u ≤ m.real (Iio x₀) + m.real {x₀} := by
    rw [← measureReal_Iic_eq, ← ProbabilityTheory.cdf_eq_real]
    exact cdfQuantile_mem m hu
  have ha₀ : m.real (Iio x₀) ≤ u := by
    have h1 := StieltjesFunction.measure_Iio (cdf m) (tendsto_cdf_atBot m) x₀
    rw [measure_cdf, sub_zero] at h1
    have h2 : Function.leftLim (cdf m) x₀ ≤ u := by
      rw [Monotone.leftLim_eq_sSup (monotone_cdf m)]
      refine csSup_le (nonempty_Iio.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ((hlt x).1 hx).le
    rw [measureReal_def, h1, ENNReal.toReal_ofReal']
    exact max_le h2 hu.1.le
  have hset : {q : ℝ × I | distribTransform m q.1 q.2 < u} =
      Iio x₀ ×ˢ univ ∪ {x₀} ×ˢ {θ : I | m.real (Iio x₀) + θ * m.real {x₀} < u} := by
    ext ⟨x, θ⟩
    simp only [mem_ofPred_eq, mem_union, mem_prod, mem_Iio, mem_univ, and_true,
      mem_singleton_iff, distribTransform]
    constructor
    · intro h
      rcases lt_trichotomy x x₀ with hx | rfl | hx
      · exact Or.inl hx
      · exact Or.inr ⟨rfl, h⟩
      · exfalso
        have h1 : cdf m x₀ ≤ m.real (Iio x) := by
          rw [ProbabilityTheory.cdf_eq_real]
          exact measureReal_mono (Iic_subset_Iio.2 hx)
        have h2 : 0 ≤ (θ : ℝ) * m.real {x} := mul_nonneg θ.2.1 measureReal_nonneg
        have h3 := cdfQuantile_mem m hu
        linarith
    · rintro (hx | ⟨rfl, h⟩)
      · calc m.real (Iio x) + θ * m.real {x} ≤ cdf m x := by
              rw [ProbabilityTheory.cdf_eq_real, measureReal_Iic_eq]
              gcongr
              exact mul_le_of_le_one_left measureReal_nonneg θ.2.2
          _ < u := (hlt x).1 hx
      · exact h
  have hB : MeasurableSet {θ : I | m.real (Iio x₀) + θ * m.real {x₀} < u} :=
    measurableSet_lt (measurable_const.add (measurable_subtype_coe.mul measurable_const))
      measurable_const
  have hdisj : Disjoint (Iio x₀ ×ˢ (univ : Set I))
      ({x₀} ×ˢ {θ : I | m.real (Iio x₀) + θ * m.real {x₀} < u}) :=
    disjoint_prod.2 (Or.inl (disjoint_singleton_right.2 (lt_irrefl x₀)))
  rw [hset, measure_union hdisj ((measurableSet_singleton x₀).prod hB), Measure.prod_prod,
    Measure.prod_prod, measure_univ, mul_one]
  rcases (measureReal_nonneg : 0 ≤ m.real {x₀}).eq_or_lt with hb | hb
  · -- No atom at the quantile: the mass below it is `u`.
    have hm0 : m {x₀} = 0 := by
      rw [← ofReal_measureReal, ← hb, ENNReal.ofReal_zero]
    rw [hm0, zero_mul, add_zero, ← ofReal_measureReal]
    congr 1
    linarith
  · -- An atom at the quantile: the uniform `θ` splits it.
    set a₀ := m.real (Iio x₀) with ha₀def
    set b₀ := m.real {x₀} with hb₀def
    have hc0 : 0 ≤ (u - a₀) / b₀ := div_nonneg (by linarith) hb.le
    have hc1 : (u - a₀) / b₀ ≤ 1 := (div_le_one hb).2 (by linarith)
    have hBc : {θ : I | a₀ + θ * b₀ < u} = Iio ⟨(u - a₀) / b₀, hc0, hc1⟩ := by
      ext θ
      simp only [mem_ofPred_eq, mem_Iio, ← Subtype.coe_lt_coe]
      rw [lt_div_iff₀ hb]
      constructor <;> intro h <;> linarith
    rw [hBc, unitInterval.volume_Iio, Subtype.coe_mk, ← ofReal_measureReal (s := Iio x₀),
      ← ofReal_measureReal (s := {x₀}), ← ENNReal.ofReal_mul measureReal_nonneg,
      ← ENNReal.ofReal_add measureReal_nonneg (mul_nonneg hb.le hc0)]
    congr 1
    field_simp
    ring

/-- The distributional transform of the identity: for a probability measure `m` on `ℝ`, the map
`(x, θ) ↦ distribTransform m x θ` sends `m.prod volume` on `ℝ × [0, 1]` to the uniform law
`volume.restrict (Icc 0 1)`. -/
theorem map_distribTransform_prod (m : Measure ℝ) [IsProbabilityMeasure m] :
    (m.prod (volume : Measure I)).map (fun q => distribTransform m q.1 q.2) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  have hT : Measurable fun q : ℝ × I => distribTransform m q.1 q.2 :=
    (measurable_distribTransform m).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine ext_of_generate_finite (range Iio)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ)) isPiSystem_Iio ?_ (by simp)
  rintro _ ⟨u, rfl⟩
  rw [Measure.map_apply hT measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  change (m.prod (volume : Measure I)) {q : ℝ × I | distribTransform m q.1 q.2 < u} = _
  rcases le_or_gt u 0 with hu0 | hu0
  · have h1 : {q : ℝ × I | distribTransform m q.1 q.2 < u} = ∅ :=
      eq_empty_of_forall_notMem fun q hq =>
        (not_lt.2 (hu0.trans (distribTransform_nonneg m q.1 q.2.2.1))) hq
    have h2 : Iio u ∩ Icc (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (not_lt.2 (hu0.trans hx.2.1)) hx.1
    rw [h1, h2, measure_empty, measure_empty]
  rcases lt_or_ge u 1 with hu1 | hu1
  · rw [measure_distribTransform_lt m ⟨hu0, hu1⟩]
    have h : Iio u ∩ Icc (0 : ℝ) 1 = Ico 0 u := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨hxu, hx0, -⟩
        exact ⟨hx0, hxu⟩
      · rintro ⟨hx0, hxu⟩
        exact ⟨hxu, hx0, hxu.le.trans hu1.le⟩
    rw [h, Real.volume_Ico, sub_zero]
  · -- For `u ≥ 1` both sides are `1`.
    have hR : volume (Iio u ∩ Icc (0 : ℝ) 1) = 1 := by
      apply le_antisymm
      · calc volume (Iio u ∩ Icc (0 : ℝ) 1) ≤ volume (Icc (0 : ℝ) 1) :=
              measure_mono inter_subset_right
          _ = 1 := by simp
      · calc (1 : ENNReal) = volume (Ico (0 : ℝ) 1) := by simp
          _ ≤ volume (Iio u ∩ Icc (0 : ℝ) 1) :=
              measure_mono fun x hx => ⟨hx.2.trans_le hu1, hx.1, hx.2.le⟩
    rw [hR]
    refine le_antisymm prob_le_one (le_of_forall_lt fun c hc => ?_)
    obtain ⟨v, hv0, hcv, hv1⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
    have hv0' : 0 < v := by
      by_contra h
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hcv
      exact ENNReal.not_lt_zero hcv
    have hv1' : v < 1 := by
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hv1
    calc c < ENNReal.ofReal v := hcv
      _ = (m.prod volume) {q : ℝ × I | distribTransform m q.1 q.2 < v} :=
          (measure_distribTransform_lt m ⟨hv0', hv1'⟩).symm
      _ ≤ (m.prod volume) {q : ℝ × I | distribTransform m q.1 q.2 < u} :=
          measure_mono fun q hq => lt_of_lt_of_le hq (hv1'.le.trans hu1)

/-- **The distributional transform is uniform** (Rüschendorf 2009, Proposition 2.1). Let $\mu$
be a probability measure on $\Omega$ and let $X : \Omega \to \mathbb{R}$ be almost everywhere
measurable, with law $m = X_* \mu$ (`μ.map X`). On $\Omega \times [0, 1]$ with the product of
$\mu$ and Lebesgue measure on $[0, 1]$, the random variable
$(\omega, \theta) \mapsto F_m(X(\omega), \theta) = \mu(X < X(\omega)) + \theta \cdot
\mu(X = X(\omega))$ is uniformly distributed on $[0, 1]$: its law is Lebesgue measure restricted
to $[0, 1]$. No continuity of the distribution function of $X$ is assumed. -/
theorem hasLaw_distribTransform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) :
    HasLaw (fun q : Ω × I => distribTransform (μ.map X) (X q.1) q.2)
      (volume.restrict (Icc (0 : ℝ) 1)) (μ.prod volume) := by
  set Y := hX.mk X
  have hY : Measurable Y := hX.measurable_mk
  have hmap : μ.map X = μ.map Y := Measure.map_congr hX.ae_eq_mk
  have hT : Measurable fun q : ℝ × I => distribTransform (μ.map Y) q.1 q.2 :=
    (measurable_distribTransform (μ.map Y)).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have h1 : HasLaw (fun q : ℝ × I => distribTransform (μ.map Y) q.1 q.2)
      (volume.restrict (Icc (0 : ℝ) 1)) ((μ.map Y).prod volume) :=
    ⟨hT.aemeasurable, map_distribTransform_prod (μ.map Y)⟩
  have h2 : HasLaw (Prod.map Y id) ((μ.map Y).prod volume) (μ.prod (volume : Measure I)) := by
    refine ⟨(hY.prodMap measurable_id).aemeasurable, ?_⟩
    rw [← Measure.map_prod_map μ volume hY measurable_id, Measure.map_id]
  rw [hmap]
  refine (h1.comp h2).congr ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hX.ae_eq_mk]
    with q hq
  simp [hq, Y]

end MathlibExt.Probability
