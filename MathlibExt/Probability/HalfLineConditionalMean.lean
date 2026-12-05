/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Conditional means of a real distribution on half-lines

For a finite measure `μ` on `ℝ`, the mean of the identity on a half-line, `∫ x in Iic c, x ∂μ`
or `∫ x in Ici c, x ∂μ`, lies between the endpoint times the half-line's measure and the
other bound the half-line allows. Dividing by that measure gives the conditional means
`E(X | X ≤ c)` and `E(X | X ≥ c)` of a random variable `X` with law `μ`, and both increase
with `c`.

## Main results

* `MathlibExt.Probability.setIntegral_Iic_id_le_mul`,
  `MathlibExt.Probability.mul_le_setIntegral_Ici_id`: `∫ x in Iic c, x ∂μ ≤ c μ(Iic c)` and
  `c μ(Ici c) ≤ ∫ x in Ici c, x ∂μ`.
* `MathlibExt.Probability.setIntegral_Iio_id_lt_mul`,
  `MathlibExt.Probability.mul_lt_setIntegral_Ioi_id`: the strict forms on the open half-lines,
  when they have positive measure.
* `MathlibExt.Probability.condMean_Iic_mono`, `MathlibExt.Probability.condMean_Ici_mono`:
  `E(X | X ≤ c)` and `E(X | X ≥ c)` are nondecreasing in `c`.

## References

* A. R. Admati and P. Pfleiderer, "The 'Wall Street Walk' and Shareholder Activism: Exit as a
  Form of Voice", *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering of the July 2007
  Stanford GSB Research Paper No. 1918(R2) (the version read): the proof of Proposition 1 in
  the appendix uses that both conditional means are nondecreasing.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.Probability

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- **The mean below a point is at most the point.** For a finite measure `μ` on `ℝ` under
which the identity is integrable on `(-∞, c]`,
`∫ x in (-∞, c], x ∂μ ≤ c · μ((-∞, c])`.

Source: derived here. -/
theorem setIntegral_Iic_id_le_mul {c : ℝ} (h : IntegrableOn (fun x : ℝ => x) (Iic c) μ) :
    ∫ x in Iic c, x ∂μ ≤ c * μ.real (Iic c) := by
  calc ∫ x in Iic c, x ∂μ ≤ ∫ _ in Iic c, c ∂μ :=
        setIntegral_mono_on h (integrableOn_const (measure_ne_top _ _)) measurableSet_Iic
          fun x hx => hx
    _ = c * μ.real (Iic c) := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **The mean above a point is at least the point.** For a finite measure `μ` on `ℝ` under
which the identity is integrable on `[c, ∞)`, `c · μ([c, ∞)) ≤ ∫ x in [c, ∞), x ∂μ`.

Source: derived here. -/
theorem mul_le_setIntegral_Ici_id {c : ℝ} (h : IntegrableOn (fun x : ℝ => x) (Ici c) μ) :
    c * μ.real (Ici c) ≤ ∫ x in Ici c, x ∂μ := by
  have := setIntegral_ge_of_const_le measurableSet_Ici (measure_ne_top μ _)
    (fun x (hx : x ∈ Ici c) => hx) h
  rwa [smul_eq_mul, mul_comm] at this

/-- **Strict bound below a point.** For a finite measure `μ` on `ℝ` under which the identity is
integrable on `(-∞, c)` and `μ((-∞, c)) > 0`, `∫ x in (-∞, c), x ∂μ < c · μ((-∞, c))`.

Source: derived here. -/
theorem setIntegral_Iio_id_lt_mul {c : ℝ} (h : IntegrableOn (fun x : ℝ => x) (Iio c) μ)
    (hpos : 0 < μ (Iio c)) : ∫ x in Iio c, x ∂μ < c * μ.real (Iio c) := by
  have hint : IntegrableOn (fun x : ℝ => c - x) (Iio c) μ :=
    (integrableOn_const (measure_ne_top _ _)).sub h
  have hgap : 0 < ∫ x in Iio c, (c - x) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · refine hpos.trans_le (measure_mono fun x hx => ⟨?_, hx⟩)
      exact sub_ne_zero.mpr (ne_of_gt (show x < c from hx))
    · exact (ae_restrict_iff' measurableSet_Iio).mpr
        (Filter.Eventually.of_forall fun x (hx : x < c) => sub_nonneg.mpr hx.le)
  rw [integral_sub (integrableOn_const (measure_ne_top _ _)) h, setIntegral_const,
    smul_eq_mul] at hgap
  linarith

/-- **Strict bound above a point.** For a finite measure `μ` on `ℝ` under which the identity is
integrable on `(c, ∞)` and `μ((c, ∞)) > 0`, `c · μ((c, ∞)) < ∫ x in (c, ∞), x ∂μ`.

Source: derived here. -/
theorem mul_lt_setIntegral_Ioi_id {c : ℝ} (h : IntegrableOn (fun x : ℝ => x) (Ioi c) μ)
    (hpos : 0 < μ (Ioi c)) : c * μ.real (Ioi c) < ∫ x in Ioi c, x ∂μ := by
  have hint : IntegrableOn (fun x : ℝ => x - c) (Ioi c) μ :=
    h.sub (integrableOn_const (measure_ne_top _ _))
  have hgap : 0 < ∫ x in Ioi c, (x - c) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · refine hpos.trans_le (measure_mono fun x hx => ⟨?_, hx⟩)
      exact sub_ne_zero.mpr (ne_of_gt (show c < x from hx))
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun x (hx : c < x) => sub_nonneg.mpr hx.le)
  rw [integral_sub h (integrableOn_const (measure_ne_top _ _)), setIntegral_const,
    smul_eq_mul] at hgap
  linarith

/-- **The conditional mean below a point increases with the point.** For a finite measure `μ`
on `ℝ`, points `c ≤ d` with `μ((-∞, c]) > 0`, and the identity integrable on `(-∞, d]`,
`E(X | X ≤ c) ≤ E(X | X ≤ d)` for `X` with law `μ`, where
`E(X | X ≤ c) = (∫ x in (-∞, c], x ∂μ) / μ((-∞, c])`.

Source: used in A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685,
numbering of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read):
appendix, proof of Proposition 1, without proof; proved here. -/
theorem condMean_Iic_mono {c d : ℝ} (hcd : c ≤ d) (hc : 0 < μ (Iic c))
    (h : IntegrableOn (fun x : ℝ => x) (Iic d) μ) :
    (∫ x in Iic c, x ∂μ) / μ.real (Iic c) ≤ (∫ x in Iic d, x ∂μ) / μ.real (Iic d) := by
  have hc' : 0 < μ.real (Iic c) := ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)
  have hsplit : Iic d = Iic c ∪ Ioc c d := (Iic_union_Ioc_eq_Iic hcd).symm
  have hdisj : Disjoint (Iic c) (Ioc c d) :=
    Set.disjoint_left.mpr fun x hx hx' => (not_le.mpr hx'.1) hx
  have hIc : IntegrableOn (fun x : ℝ => x) (Iic c) μ := h.mono_set (Iic_subset_Iic.mpr hcd)
  have hIoc : IntegrableOn (fun x : ℝ => x) (Ioc c d) μ :=
    h.mono_set fun x hx => (show x ≤ d from hx.2)
  have hint : ∫ x in Iic d, x ∂μ = (∫ x in Iic c, x ∂μ) + ∫ x in Ioc c d, x ∂μ := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hIc hIoc]
  have hmeas : μ.real (Iic d) = μ.real (Iic c) + μ.real (Ioc c d) := by
    rw [hsplit, measureReal_union hdisj measurableSet_Ioc]
  have hlow : ∫ x in Iic c, x ∂μ ≤ c * μ.real (Iic c) := setIntegral_Iic_id_le_mul hIc
  have hmid : c * μ.real (Ioc c d) ≤ ∫ x in Ioc c d, x ∂μ := by
    have := setIntegral_ge_of_const_le measurableSet_Ioc (measure_ne_top μ _)
      (fun x (hx : x ∈ Ioc c d) => hx.1.le) hIoc
    rwa [smul_eq_mul, mul_comm] at this
  have hJ : 0 ≤ μ.real (Ioc c d) := measureReal_nonneg
  rw [hint, hmeas, div_le_div_iff₀ hc' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hlow hJ, mul_le_mul_of_nonneg_right hmid hc'.le]

/-- **The conditional mean above a point increases with the point.** For a finite measure `μ`
on `ℝ`, points `c ≤ d` with `μ([d, ∞)) > 0`, and the identity integrable on `[c, ∞)`,
`E(X | X ≥ c) ≤ E(X | X ≥ d)` for `X` with law `μ`, where
`E(X | X ≥ c) = (∫ x in [c, ∞), x ∂μ) / μ([c, ∞))`.

Source: used in A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685,
numbering of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read):
appendix, proof of Proposition 1, without proof; proved here. -/
theorem condMean_Ici_mono {c d : ℝ} (hcd : c ≤ d) (hd : 0 < μ (Ici d))
    (h : IntegrableOn (fun x : ℝ => x) (Ici c) μ) :
    (∫ x in Ici c, x ∂μ) / μ.real (Ici c) ≤ (∫ x in Ici d, x ∂μ) / μ.real (Ici d) := by
  have hd' : 0 < μ.real (Ici d) := ENNReal.toReal_pos hd.ne' (measure_ne_top _ _)
  have hsplit : Ici c = Ico c d ∪ Ici d := (Ico_union_Ici_eq_Ici hcd).symm
  have hdisj : Disjoint (Ico c d) (Ici d) :=
    Set.disjoint_left.mpr fun x hx hx' => (not_le.mpr hx.2) hx'
  have hId : IntegrableOn (fun x : ℝ => x) (Ici d) μ := h.mono_set (Ici_subset_Ici.mpr hcd)
  have hIco : IntegrableOn (fun x : ℝ => x) (Ico c d) μ :=
    h.mono_set fun x hx => (show c ≤ x from hx.1)
  have hint : ∫ x in Ici c, x ∂μ = (∫ x in Ico c d, x ∂μ) + ∫ x in Ici d, x ∂μ := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ici hIco hId]
  have hmeas : μ.real (Ici c) = μ.real (Ico c d) + μ.real (Ici d) := by
    rw [hsplit, measureReal_union hdisj measurableSet_Ici]
  have hhigh : d * μ.real (Ici d) ≤ ∫ x in Ici d, x ∂μ := mul_le_setIntegral_Ici_id hId
  have hmid : ∫ x in Ico c d, x ∂μ ≤ d * μ.real (Ico c d) := by
    calc ∫ x in Ico c d, x ∂μ ≤ ∫ _ in Ico c d, d ∂μ :=
          setIntegral_mono_on hIco (integrableOn_const (measure_ne_top _ _)) measurableSet_Ico
            fun x hx => hx.2.le
      _ = d * μ.real (Ico c d) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hJ : 0 ≤ μ.real (Ico c d) := measureReal_nonneg
  rw [hint, hmeas, div_le_div_iff₀ (by positivity) hd']
  nlinarith [mul_le_mul_of_nonneg_right hmid hd'.le, mul_le_mul_of_nonneg_right hhigh hJ]

end MathlibExt.Probability
