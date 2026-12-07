/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.NumberTheory.LSeries.PositiveDefiniteFormLatticeSums

/-!
# Transforms of the measures of the first example

For `q(m, n) = a m² + b m n + c n²` with integers `|b| ≤ a ≤ c` and `a > 0`, `d = 4ac - b²`,
`μ = ∑_{(m, n), n ≥ 1} δ_{q(m, n)}` and `μ' = (π/2) δ_{√d/2} + (π/√d) λ_{[√d/2, ∞)}`: for `σ > 1`,
`t^{-σ}` is integrable on `(0, ∞)` for `μ` and `μ'`, and for `Re s > 1`,
`μ̂(s) = ∑ q(m, n)^{-s}` and `μ̂'(s) = (π/2) (s/(s - 1)) (√d/2)^{-s}`.

## Proof

The integral against a sum of Dirac masses at the positive values `q(m, n)` is the sum of the
values, which converges absolutely for `Re s > 1` by the lattice sums of a positive definite form
(`MetaMathlibExt.positiveDefiniteForm_latticeSums`). For `μ'`,
`∫_{√d/2}^∞ t^{-s} dt = (√d/2)^{1-s}/(s - 1)` (`integral_Ioi_cpow_of_lt`).
-/

@[expose] public section

namespace MetaMathlibExt

open Real MeasureTheory Set

namespace ReducedFormMeasuresTransforms

variable {a b c : ℤ}

-- `q(m, n) > 0` for `n ≥ 1`.
private theorem q_pos (ha : 0 < a) (hba : |b| ≤ a) (hac : a ≤ c) (m : ℤ) (k : ℕ) :
    0 < (a : ℝ) * m ^ 2 + b * m * ((k : ℝ) + 1) + c * ((k : ℝ) + 1) ^ 2 := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : |(b : ℝ)| ≤ a := by rw [← Int.cast_abs]; exact_mod_cast hba
  have hc : (a : ℝ) ≤ c := by exact_mod_cast hac
  have hn : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbm : -((a : ℝ) * |(m : ℝ)| * ((k : ℝ) + 1)) ≤ b * m * ((k : ℝ) + 1) := by
    have : |(b : ℝ) * m| ≤ a * |(m : ℝ)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    nlinarith [neg_abs_le ((b : ℝ) * m)]
  have hm2 : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
  nlinarith [sq_nonneg (|(m : ℝ)| - ((k : ℝ) + 1) / 2), mul_pos hA (pow_pos hn 2)]

-- The real sum `∑ q(m, n)^{-σ}` over `n ≥ 1` converges for `σ > 1`.
private theorem summable_rpow (ha : 0 < a) (hba : |b| ≤ a) (hac : a ≤ c) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : ℕ × ℤ =>
      ((a : ℝ) * p.2 ^ 2 + b * p.2 * ((p.1 : ℝ) + 1) + c * ((p.1 : ℝ) + 1) ^ 2) ^ (-σ) := by
  have hD : b ^ 2 - 4 * a * c < 0 := by nlinarith [sq_abs b, abs_nonneg b]
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h := (positiveDefiniteForm_latticeSums ha hD hs).1
  have hre := Complex.reCLM.summable h
  have hinj : Function.Injective fun p : ℕ × ℤ => (p.2, ((p.1 : ℤ) + 1)) := by
    intro p p' hpp
    simp only [Prod.mk.injEq] at hpp
    exact Prod.ext (by exact_mod_cast (by linarith [hpp.2] : (p.1 : ℤ) = p'.1)) hpp.1
  refine (hre.comp_injective hinj).congr fun p => ?_
  have hq := q_pos ha hba hac p.2 p.1
  simp only [Function.comp_apply, Complex.reCLM_apply]
  rw [show (((a * p.2 ^ 2 + b * p.2 * ((p.1 : ℤ) + 1) + c * ((p.1 : ℤ) + 1) ^ 2 : ℤ) : ℂ)) =
      (((a : ℝ) * p.2 ^ 2 + b * p.2 * ((p.1 : ℝ) + 1) + c * ((p.1 : ℝ) + 1) ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow hq.le, Complex.ofReal_re]

end ReducedFormMeasuresTransforms

open ReducedFormMeasuresTransforms

/-- **Transforms of the measures of the first example.** Let `q(m, n) = a m² + b m n + c n²` with
integers `|b| ≤ a ≤ c` and `a > 0`, let `d = 4ac - b²`, let
`μ = ∑_{(m, n) ∈ ℤ × ℤ_{≥1}} δ_{q(m, n)}`, and let `μ'` be the sum of `(π/2) δ_{√d/2}` and of
`π/√d` times Lebesgue measure on `[√d/2, ∞)`. For
`σ > 1` the function `t^{-σ}` is integrable on `(0, ∞)` for `μ` and for `μ'`, and for `Re s > 1`
$$\hat\mu(s) = \int_{(0, \infty)} t^{-s} \, d\mu(t)
  = \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} q(m, n)^{-s},
  \qquad \hat\mu'(s) = \int_{(0, \infty)} t^{-s} \, d\mu'(t) = \frac\pi2 \frac{s}{s - 1}
  \Bigl(\frac{\sqrt d}{2}\Bigr)^{-s}.$$

Here `n ≥ 1` is written `k + 1` for `k : ℕ`, and the measures are written as in
`MetaMathlibExt.lintegral_reducedForm_values_le`.

Source: recomputed; Oesterlé states the transforms in his first example, J. Oesterlé, *Nombres de
classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122
(1985), 309–323, §3.3, Exemples 1) (p. 316). -/
theorem reducedForm_measures_transforms {a b c : ℤ} (ha : 0 < a) (hba : |b| ≤ a) (hac : a ≤ c) :
    (∀ σ : ℝ, 1 < σ →
      IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (Measure.sum fun p : ℕ × ℤ =>
        Measure.dirac ((a : ℝ) * p.2 ^ 2 + b * p.2 * ((p.1 : ℝ) + 1) + c * ((p.1 : ℝ) + 1) ^ 2)) ∧
      IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0)
        (ENNReal.ofReal (π / 2) • Measure.dirac (√(4 * (a : ℝ) * c - (b : ℝ) ^ 2) / 2) +
          ENNReal.ofReal (π / √(4 * (a : ℝ) * c - (b : ℝ) ^ 2)) •
            volume.restrict (Ici (√(4 * (a : ℝ) * c - (b : ℝ) ^ 2) / 2)))) ∧
    (∀ s : ℂ, 1 < s.re →
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s) ∂(Measure.sum fun p : ℕ × ℤ =>
        Measure.dirac ((a : ℝ) * p.2 ^ 2 + b * p.2 * ((p.1 : ℝ) + 1) + c * ((p.1 : ℝ) + 1) ^ 2)) =
        ∑' p : ℕ × ℤ,
          (((a : ℝ) * p.2 ^ 2 + b * p.2 * ((p.1 : ℝ) + 1) + c * ((p.1 : ℝ) + 1) ^ 2 : ℝ) : ℂ) ^
            (-s) ∧
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (-s)
          ∂(ENNReal.ofReal (π / 2) • Measure.dirac (√(4 * (a : ℝ) * c - (b : ℝ) ^ 2) / 2) +
            ENNReal.ofReal (π / √(4 * (a : ℝ) * c - (b : ℝ) ^ 2)) •
              volume.restrict (Ici (√(4 * (a : ℝ) * c - (b : ℝ) ^ 2) / 2))) =
        π / 2 * (s / (s - 1)) * ((√(4 * (a : ℝ) * c - (b : ℝ) ^ 2) / 2 : ℝ) : ℂ) ^ (-s)) := by
  set q : ℕ × ℤ → ℝ := fun p =>
    (a : ℝ) * p.2 ^ 2 + b * p.2 * ((p.1 : ℝ) + 1) + c * ((p.1 : ℝ) + 1) ^ 2 with hqdef
  set d : ℝ := 4 * (a : ℝ) * c - (b : ℝ) ^ 2 with hddef
  have hqpos : ∀ p, 0 < q p := fun p => q_pos ha hba hac p.2 p.1
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : |(b : ℝ)| ≤ a := by rw [← Int.cast_abs]; exact_mod_cast hba
  have hc : (a : ℝ) ≤ c := by exact_mod_cast hac
  have hd : 0 < d := by rw [hddef]; nlinarith [sq_abs (b : ℝ), abs_nonneg (b : ℝ)]
  set s₀ := √d / 2 with hs₀
  have hs₀pos : 0 < s₀ := by positivity
  -- the restriction of `μ` to `(0, ∞)` is `μ`
  have hrestr : (Measure.sum fun p : ℕ × ℤ => Measure.dirac (q p)).restrict (Ioi 0) =
      Measure.sum fun p : ℕ × ℤ => Measure.dirac (q p) := by
    rw [Measure.restrict_sum _ measurableSet_Ioi]
    congr 1; funext p
    exact Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff measurableSet_Ioi).2 (hqpos p))
  -- integrability for `μ`, of any `f` with `‖f t‖ = t^{-σ}` on `(0, ∞)`
  have hintμ : ∀ {σ : ℝ}, 1 < σ → ∀ f : ℝ → ℂ, Measurable f →
      (∀ t, 0 < t → ‖f t‖ = t ^ (-σ)) →
      Integrable f (Measure.sum fun p : ℕ × ℤ => Measure.dirac (q p)) := by
    intro σ hσ f hf hnorm
    rw [integrable_sum_measure_iff]
    refine ⟨fun p => integrable_dirac eNorm_lt_top, ?_⟩
    refine (summable_rpow ha hba hac hσ).congr fun p => ?_
    rw [integral_dirac, hnorm _ (hqpos p)]
  -- the measure `μ'`
  have hrestr' : (volume.restrict (Ici s₀)).restrict (Ioi 0) = volume.restrict (Ioi s₀) := by
    rw [Measure.restrict_restrict measurableSet_Ioi, show Ioi (0 : ℝ) ∩ Ici s₀ = Ici s₀ by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      exact ⟨fun h => h.2, fun h => ⟨hs₀pos.trans_le h, h⟩⟩]
    exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  have hdirac' : (Measure.dirac s₀).restrict (Ioi 0) = Measure.dirac s₀ :=
    Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff measurableSet_Ioi).2 hs₀pos)
  refine ⟨fun σ hσ => ⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩⟩
  · -- integrability for `μ`
    rw [IntegrableOn, hrestr]
    rw [integrable_sum_measure_iff]
    refine ⟨fun p => integrable_dirac eNorm_lt_top, ?_⟩
    refine (summable_rpow ha hba hac hσ).congr fun p => ?_
    rw [integral_dirac, Real.norm_of_nonneg (Real.rpow_nonneg (hqpos p).le _)]
  · -- integrability for `μ'`
    rw [IntegrableOn, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, hdirac',
      hrestr']
    refine Integrable.add_measure (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
      (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
    · exact integrable_dirac eNorm_lt_top
    · exact integrableOn_Ioi_rpow_of_lt (by linarith) hs₀pos
  · -- the transform of `μ`
    rw [hrestr, integral_sum_measure (hintμ hs (fun t : ℝ => (t : ℂ) ^ (-s)) (by fun_prop)
      fun t ht => by rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.neg_re])]
    exact tsum_congr fun p => integral_dirac _ _
  · -- the transform of `μ'`
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, hdirac', hrestr']
    rw [integral_add_measure (Integrable.smul_measure (integrable_dirac eNorm_lt_top)
        ENNReal.ofReal_ne_top) (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_Ioi_cpow_of_lt (by simp; linarith) hs₀pos,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    · have hsd : √d = 2 * s₀ := by rw [hs₀]; ring
      have hs1 : s - 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hs₀c : ((s₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs₀pos.ne'
      have hs1' : (1 : ℂ) - s ≠ 0 := fun h => hs1 (by linear_combination -h)
      have hpow : ((s₀ : ℝ) : ℂ) ^ (-s + 1) = (s₀ : ℂ) * (s₀ : ℂ) ^ (-s) := by
        rw [Complex.cpow_add _ _ hs₀c, Complex.cpow_one, mul_comm]
      rw [hpow, hsd]
      simp only [Complex.real_smul]
      push_cast
      field_simp
      linear_combination ((s₀ : ℂ) ^ (-s)) * inv_mul_cancel₀ hs1'
    · refine (integrableOn_Ioi_cpow_of_lt (by simp; linarith) hs₀pos)

end MetaMathlibExt
