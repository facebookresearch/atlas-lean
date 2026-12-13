/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.LaplaceTransform.Basic

import MathlibExt.Analysis.LaplaceTransform.BasicProperties
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Characteristic roots of the linearized distributed delay equation

This module defines the complex zero extension and characteristic roots of a density.
For `K` nonnegative and integrable on `[0, ∞)` with integral one, real `β > 0`, `V > 0`,
`μ ≥ 0`, and arbitrary real `k₁`, `k₂`, `γ`, it proves the stability and positive-real-root
criteria using Laplace-transform bounds and continuity.

Source: T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age structured models
and state dependent distributed delay differential equations", Mathematical Biosciences and
Engineering 16(5) (2019), 5419–5450, Section 3.1, equation (3.7) and Proposition 3.2,
pages 5426–5429, https://doi.org/10.3934/mbe.2019270.
-/

@[expose] public section

namespace WantedExt.Biology.CharacteristicRootsWanted

open MeasureTheory

/-- The complex-valued zero extension of a density on `[0, ∞)`. -/
noncomputable def complexZeroExtension (K : ℝ → ℝ) : ℝ → ℂ :=
  (Set.Ici (0 : ℝ)).indicator (fun t => (K t : ℂ))

/-- A characteristic root: for `K : ℝ → ℝ` and real `β`, `V`, `μ`, `k₁`, `k₂`, `γ`, a complex number
`z` such that the one-sided Laplace transform `L[K]` of `complexZeroExtension K` converges
absolutely at `(μ + z) / V` and `z - (k₁ - γ) - k₂ (β / V) L[K]((μ + z) / V) = 0`. -/
def IsCharacteristicRoot (K : ℝ → ℝ) (β V μ k₁ k₂ γ : ℝ) (z : ℂ) : Prop :=
  LaplaceConvergent (complexZeroExtension K) (((μ : ℂ) + z) / (V : ℂ)) ∧
    z - ((k₁ - γ : ℝ) : ℂ) - ((k₂ * (β / V) : ℝ) : ℂ) *
      laplace (complexZeroExtension K) (((μ : ℂ) + z) / (V : ℂ)) = 0

private lemma kernel_norm (K : ℝ → ℝ) (s : ℂ) (t : ℝ) (ht : 0 ≤ K t) :
    ‖Complex.exp (-s * (t : ℂ)) * (K t : ℂ)‖ = Real.exp (-s.re * t) * K t := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  simp [Complex.mul_re]

private lemma weight_bound (K : ℝ → ℝ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hKt : 0 ≤ K t) : Real.exp (-s * t) * K t ≤ K t := by
  have he : Real.exp (-s * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ht)
  simpa using mul_le_mul_of_nonneg_right he hKt

private lemma weighted_integrable (K : ℝ → ℝ)
    (hK_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ K t)
    (hK_integrable : IntegrableOn K (Set.Ici (0 : ℝ))) (s : ℝ) (hs : 0 ≤ s) :
    IntegrableOn (fun t => Real.exp (-s * t) * K t) (Set.Ioi (0 : ℝ)) := by
  have hKi : IntegrableOn K (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hK_integrable
  have hc : Continuous (fun t : ℝ => Real.exp (-s * t)) := by fun_prop
  refine hKi.mono' (hc.aestronglyMeasurable.mul hKi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hKt := hK_nonneg t (le_of_lt ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hKt)]
  exact weight_bound K s t hs ht.le hKt

private lemma laplace_real (K : ℝ → ℝ) (s : ℝ) :
    laplace (complexZeroExtension K) (s : ℂ) =
      ((∫ t : ℝ in Set.Ioi 0, Real.exp (-s * t) * K t : ℝ) : ℂ) := by
  unfold laplace
  calc
    _ = ∫ t : ℝ in Set.Ioi 0, ((Real.exp (-s * t) * K t : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      simp only [complexZeroExtension,
        Set.indicator_of_mem (show t ∈ Set.Ici (0 : ℝ) from ht.le), smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    _ = _ := integral_ofReal

private lemma laplace_convergent (K : ℝ → ℝ)
    (hK_integrable : IntegrableOn K (Set.Ici (0 : ℝ))) (s : ℂ) (hs : 0 ≤ s.re) :
    LaplaceConvergent (complexZeroExtension K) s := by
  have hKi : IntegrableOn K (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hK_integrable
  have hzero : LaplaceConvergent (complexZeroExtension K) 0 := by
    refine hKi.ofReal.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [complexZeroExtension,
      Set.indicator_of_mem (show t ∈ Set.Ici (0 : ℝ) from ht.le)]
  exact hzero.mono_re (by simpa using hs)

private lemma laplace_norm_le (K : ℝ → ℝ)
    (hK_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ K t)
    (hK_integrable : IntegrableOn K (Set.Ici (0 : ℝ))) (s : ℂ) (a : ℝ)
    (ha : 0 ≤ a) (has : a ≤ s.re) :
    ‖laplace (complexZeroExtension K) s‖ ≤
      (laplace (complexZeroExtension K) (a : ℂ)).re := by
  rw [laplace_real, Complex.ofReal_re]
  unfold laplace
  refine norm_integral_le_of_norm_le (weighted_integrable K hK_nonneg hK_integrable a ha) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [complexZeroExtension,
    Set.indicator_of_mem (show t ∈ Set.Ici (0 : ℝ) from ht.le), smul_eq_mul]
  rw [kernel_norm K s t (hK_nonneg t ht.le)]
  apply mul_le_mul_of_nonneg_right _ (hK_nonneg t ht.le)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg has) ht.le

private lemma laplace_at_zero (K : ℝ → ℝ)
    (hK_mass : ∫ t : ℝ in Set.Ici 0, K t = 1) :
    laplace (complexZeroExtension K) 0 = 1 := by
  rw [← Complex.ofReal_zero, laplace_real]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [← integral_Ici_eq_integral_Ioi, hK_mass, Complex.ofReal_one]

private lemma laplace_continuous (K : ℝ → ℝ)
    (hK_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ K t)
    (hK_integrable : IntegrableOn K (Set.Ici (0 : ℝ))) :
    ContinuousOn (fun s : ℝ => (laplace (complexZeroExtension K) (s : ℂ)).re)
      (Set.Ici 0) := by
  simp only [laplace_real, Complex.ofReal_re]
  have hKi : IntegrableOn K (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hK_integrable
  refine continuousOn_of_dominated (bound := K) ?_ ?_ hKi ?_
  · intro s _
    have hc : Continuous (fun t : ℝ => Real.exp (-s * t)) := by fun_prop
    exact hc.aestronglyMeasurable.mul hKi.aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hK_nonneg t ht.le))]
    exact weight_bound K s t hs ht.le (hK_nonneg t ht.le)
  · exact Filter.Eventually.of_forall fun t => (by fun_prop :
      Continuous (fun s : ℝ => Real.exp (-s * t) * K t)).continuousOn

/-- **Characteristic roots of the linearized distributed delay equation.** Let `K` be a
probability density on `[0, ∞)`: it is nonnegative there, integrable there (including almost
everywhere measurability), and has integral one. Values of `K` on negative arguments are
ignored by `complexZeroExtension`. The endpoint `0` has zero Lebesgue measure, so normalization
on `[0, ∞)` also normalizes the one-sided transform on `(0, ∞)`.

For `β > 0`, `V > 0`, `μ ≥ 0` and arbitrary real `k₁`, `k₂`, `γ`, consider the characteristic
equation `λ - (k₁ - γ) - k₂ (β / V) L[K]((μ + λ) / V) = 0` on the domain of absolute
convergence. If `|k₂| (β / V) L[K](μ / V) < γ - k₁`, every characteristic root has negative
real part. If `k₂ (β / V) L[K](μ / V) > γ - k₁`, a strictly positive real characteristic root
exists. The threshold uses the real part of the complex transform: at the nonnegative real
argument `μ / V`, the transform is real and absolutely convergent. Here `V`, `μ`, `γ` denote
the source's equilibrium coefficients `V_a^*`, `μ^*`, `γ^*`.

Source: T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age structured models
and state dependent distributed delay differential equations", Mathematical Biosciences and
Engineering 16(5) (2019), 5419–5450, Section 3.1, equation (3.7) and Proposition 3.2,
pages 5426–5429, https://doi.org/10.3934/mbe.2019270. -/
public theorem characteristic_roots (K : ℝ → ℝ)
    (hK_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ K t)
    (hK_integrable : IntegrableOn K (Set.Ici (0 : ℝ)))
    (hK_mass : ∫ t : ℝ in Set.Ici 0, K t = 1)
    (β V μ k₁ k₂ γ : ℝ) (hβ : 0 < β) (hV : 0 < V) (hμ : 0 ≤ μ) :
    (|k₂| * (β / V) * (laplace (complexZeroExtension K) ((μ / V : ℝ) : ℂ)).re <
        γ - k₁ →
      ∀ z : ℂ, IsCharacteristicRoot K β V μ k₁ k₂ γ z → z.re < 0) ∧
    (γ - k₁ < k₂ * (β / V) * (laplace (complexZeroExtension K) ((μ / V : ℝ) : ℂ)).re →
      ∃ r : ℝ, 0 < r ∧ IsCharacteristicRoot K β V μ k₁ k₂ γ (r : ℂ))
    := by
  have hratio : 0 < β / V := div_pos hβ hV
  have hbase : 0 ≤ μ / V := div_nonneg hμ hV.le
  constructor
  · intro hthreshold z hz
    by_contra hneg
    have hzre : 0 ≤ z.re := le_of_not_gt hneg
    let s : ℂ := ((μ : ℂ) + z) / (V : ℂ)
    have hsre : s.re = (μ + z.re) / V := by simp [s, Complex.div_ofReal_re]
    have hbs : μ / V ≤ s.re := by
      rw [hsre]
      exact div_le_div_of_nonneg_right (by linarith) hV.le
    have hnorm := laplace_norm_le K hK_nonneg hK_integrable s (μ / V) hbase hbs
    have hfeedback :
        (((k₂ * (β / V) : ℝ) : ℂ) * laplace (complexZeroExtension K) s).re ≤
          |k₂| * (β / V) * (laplace (complexZeroExtension K) ((μ / V : ℝ) : ℂ)).re := by
      calc
        _ ≤ ‖((k₂ * (β / V) : ℝ) : ℂ) * laplace (complexZeroExtension K) s‖ :=
          Complex.re_le_norm _
        _ = |k₂| * (β / V) * ‖laplace (complexZeroExtension K) s‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos hratio]
        _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (mul_nonneg (abs_nonneg _) hratio.le)
    have heq := congrArg Complex.re hz.2
    change (z - ((k₁ - γ : ℝ) : ℂ) -
      ((k₂ * (β / V) : ℝ) : ℂ) * laplace (complexZeroExtension K) s).re = 0 at heq
    simp only [Complex.sub_re, Complex.ofReal_re] at heq
    linarith
  · intro hthreshold
    let c : ℝ := k₂ * (β / V)
    let f : ℝ → ℝ := fun r => r - (k₁ - γ) -
      c * (laplace (complexZeroExtension K) (((μ + r) / V : ℝ) : ℂ)).re
    have harg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ (μ + r) / V :=
      div_nonneg (add_nonneg hμ hr) hV.le
    have hLbound (r : ℝ) (hr : 0 ≤ r) :
        |(laplace (complexZeroExtension K) (((μ + r) / V : ℝ) : ℂ)).re| ≤ 1 := by
      have hn := laplace_norm_le K hK_nonneg hK_integrable
        (((μ + r) / V : ℝ) : ℂ) 0 le_rfl (by simpa using harg r hr)
      rw [Complex.ofReal_zero, laplace_at_zero K hK_mass, Complex.one_re] at hn
      exact (Complex.abs_re_le_norm _).trans hn
    have hcont : ContinuousOn f (Set.Ici 0) := by
      have hc : Continuous (fun r : ℝ => (μ + r) / V) := by fun_prop
      have hcomp := (laplace_continuous K hK_nonneg hK_integrable).comp
        hc.continuousOn (s := Set.Ici (0 : ℝ)) (fun r hr => harg r hr)
      exact (continuous_id.sub continuous_const).continuousOn.sub
        (continuousOn_const.mul hcomp)
    have hfzero : f 0 < 0 := by
      dsimp [f, c]
      simp only [add_zero]
      linarith
    let R : ℝ := |k₁ - γ| + |c| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hcR : c * (laplace (complexZeroExtension K) (((μ + R) / V : ℝ) : ℂ)).re ≤
        |c| := by
      calc
        _ ≤ |c * (laplace (complexZeroExtension K) (((μ + R) / V : ℝ) : ℂ)).re| :=
          le_abs_self _
        _ ≤ |c| := by
          rw [abs_mul]
          simpa using mul_le_mul_of_nonneg_left (hLbound R hR.le) (abs_nonneg c)
    have hfR : 0 < f R := by
      dsimp [f, R] at *
      have := le_abs_self (k₁ - γ)
      linarith
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hR.le
      (hcont.mono (fun r hr => hr.1)) ⟨hfzero.le, hfR.le⟩
    have hrpos : 0 < r := by
      have hrne : r ≠ 0 := by
        intro he
        subst r
        linarith
      exact lt_of_le_of_ne hr.1 (Ne.symm hrne)
    refine ⟨r, hrpos, ?_, ?_⟩
    · have hs : (((μ : ℂ) + (r : ℂ)) / (V : ℂ)).re = (μ + r) / V := by
        simp [Complex.div_ofReal_re]
      exact laplace_convergent K hK_integrable _ (by rw [hs]; exact harg r hr.1)
    · have hs : ((μ : ℂ) + (r : ℂ)) / (V : ℂ) = (((μ + r) / V : ℝ) : ℂ) := by
        simp
      have hreal : laplace (complexZeroExtension K) (((μ + r) / V : ℝ) : ℂ) =
          (((laplace (complexZeroExtension K) (((μ + r) / V : ℝ) : ℂ)).re : ℝ) : ℂ) := by
        simp only [laplace_real, Complex.ofReal_re]
      rw [hs, hreal]
      dsimp [f, c] at hfr
      exact_mod_cast hfr

end WantedExt.Biology.CharacteristicRootsWanted
