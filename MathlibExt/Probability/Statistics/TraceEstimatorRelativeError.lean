/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.RademacherTraceEstimator
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.Statistics.HutchinsonTraceEstimator
import Mathlib.Probability.Independence.Integration

/-!
# Relative error of stochastic trace estimates

Martinsson and Tropp, *Randomized numerical linear algebra: foundations and algorithms*,
Acta Numerica 29 (2020), §§2.6, 4.2–4.3, Examples 4.1, 4.2 and 4.4.
https://doi.org/10.1017/S0962492920000021
The two independent-probe schemes have the same mean. Their variances differ by exactly
the contribution of the squared diagonal entries, which is positive for nonzero PSD input.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory.TraceSampling

open MeasureTheory Matrix
open Matrix.TraceSampling
open scoped ProbabilityTheory

variable {n k : ℕ}

/-- Law of a vector with independent standard real Gaussian coordinates. -/
abbrev normalLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The trace sample from a real probe vector. -/
def normalSample (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ A *ᵥ x

private theorem mean_normalSample (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ x, normalSample A x ∂normalLaw n) = A.trace := by
  let P := normalLaw n
  let X (i : Fin n) := (Function.eval i : (Fin n → ℝ) → ℝ)
  have law (i) : HasLaw (X i) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).hasLaw
  have hm (i) : MemLp (X i) 2 P := (law i).memLp (memLp_id_gaussianReal 2)
  have he (i) : (∫ x, X i x ∂P) = 0 :=
    ((law i).integral_comp (f := id) (by fun_prop)).trans integral_id_gaussianReal
  have hind : iIndepFun X P := iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hsecond (i j : Fin n) : (∫ x, X i x * X j x ∂P) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      have hv := (variance_eq_sub (hm i)).symm.trans ((law i).variance_eq.trans
        (variance_id_gaussianReal (μ := 0) (v := 1)))
      simpa [he, Pi.pow_apply, sq] using hv
    · have hz := (hind.indepFun hij).integral_mul_eq_mul_integral
          (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable
      simpa [he, hij] using hz
  exact ((hutchinson_trace_estimator (κ := Fin n) A P).1 id hm he hsecond).1

private theorem gaussian_moments {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsSymm)
    (hpos : 0 < (A * A).trace) (hk : 0 < k) :
    (∫ x, average k (normalSample A) x ∂Measure.pi (fun _ : Fin k => normalLaw n)) = A.trace ∧
      Var[average k (normalSample A); Measure.pi (fun _ : Fin k => normalLaw n)] =
        2 * (A * A).trace / k := by
  have hv : Var[normalSample A; normalLaw n] = 2 * (A * A).trace :=
    ((hutchinson_trace_estimator (κ := Fin n) A (normalLaw n)).2.1 h).1 id HasLaw.id
  have hmeas : Measurable (normalSample A) := by
    change Measurable (fun x : Fin n → ℝ => x ⬝ᵥ A *ᵥ x)
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hm := memLp_two_of_variance_ne_zero hmeas.aestronglyMeasurable (hv.trans_ne (by positivity))
  obtain ⟨he, hvk⟩ := average_moments _ hm hk
  exact ⟨he.trans (mean_normalSample A), hvk.trans (by rw [hv])⟩

private theorem relative_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hm : MemLp X 2 P) {s N : ℝ} (hk : 0 < k)
    (hs : 0 < s) (hN : 0 < N) (he : (∫ x, X x ∂P) = s)
    (hv : Var[X; P] ≤ 2 / k * N * s) {t : ℝ} (ht : 0 < t) :
    P {x | t * s ≤ |X x - s|} ≤ ENNReal.ofReal (2 / (k * (s / N) * t ^ 2)) := by
  have h := meas_ge_le_variance_div_sq hm (mul_pos ht hs)
  rw [he] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (2 / k * N * s) / (t * s) ^ 2 := div_le_div_of_nonneg_right hv (sq_nonneg _)
    _ = _ := by field_simp

open scoped Matrix.Norms.L2Operator in
private theorem spectral_norm_pos {A : Matrix (Fin n) (Fin n) ℝ} (h : A ≠ 0) :
    0 < ‖toEuclideanCLM (𝕜 := ℝ) A‖ := by
  rw [l2_opNorm_toEuclideanCLM]
  exact norm_pos_iff.mpr h

open scoped Matrix.Norms.Frobenius in
/-- **Variance and relative error of the Rademacher trace estimator.** For a nonzero real
positive semidefinite matrix, both sign and Gaussian averages are unbiased. The sign variance
is four times the sum of squared entries strictly above the diagonal divided by the number
of probes, strictly less than the Gaussian variance. The latter is twice the squared Frobenius
norm divided by the number of probes. Both relative-error probabilities satisfy the same
Chebyshev bound in terms of the intrinsic dimension (trace divided by Euclidean operator norm).

See Martinsson and Tropp, §§2.6 and 4.2–4.3, Examples 4.1, 4.2, 4.4. -/
theorem trace_estimator_relative_error {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hne : A ≠ 0) (hk : 0 < k) :
    let R := average k (signSample A)
    let G := average k (normalSample A)
    let P := Measure.pi fun _ : Fin k => signLaw n
    let Q := Measure.pi fun _ : Fin k => normalLaw n
    let N := ‖toEuclideanCLM (𝕜 := ℝ) A‖
    let r := A.trace / N
    (∫ x, R x ∂P) = A.trace ∧ (∫ x, G x ∂Q) = A.trace ∧
    Var[R; P] = 4 / k * upperSum (fun i j => A i j ^ 2) ∧ Var[R; P] < Var[G; Q] ∧
    Var[G; Q] = 2 / k * ‖A‖ ^ 2 ∧ Var[G; Q] = 2 / k * (A ^ 2).trace ∧
    Var[G; Q] ≤ 2 / k * N * A.trace ∧ 1 ≤ r ∧ r ≤ A.rank ∧
    ∀ t : ℝ, 0 < t →
      P {x | t * A.trace ≤ |R x - A.trace|} ≤ ENNReal.ofReal (2 / (k * r * t ^ 2)) ∧
      Q {x | t * A.trace ≤ |G x - A.trace|} ≤ ENNReal.ofReal (2 / (k * r * t ^ 2)) := by
  dsimp only
  let N := ‖toEuclideanCLM (𝕜 := ℝ) A‖
  have hs := hA.isHermitian.isSymm
  have hd := diag_sq_pos hA hne
  have hf := frobenius_sq A
  have htr := trace_mul_self hs
  have he := sum_split (fun i j => A i j ^ 2) (fun i j => by rw [hs.apply i j])
  have hns : 0 ≤ upperSum (fun i j => A i j ^ 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 < (A * A).trace := by linarith
  have hN : 0 < N := spectral_norm_pos hne
  obtain ⟨hNt, htN, hsq⟩ := spectral_bounds hA
  change N ≤ A.trace at hNt
  change A.trace ≤ A.rank * N at htN
  change (A * A).trace ≤ N * A.trace at hsq
  have ht := hN.trans_le hNt
  obtain ⟨er, vr⟩ := rademacher_moments hs hk
  obtain ⟨eg, vg⟩ := gaussian_moments hs hpos hk
  have hscale : 0 < 2 / (k : ℝ) := by positivity
  have hvg : variance _ _ = 2 / (k : ℝ) * (A * A).trace := vg.trans (by ring)
  have hvlt : Var[average k (signSample A); Measure.pi (fun _ : Fin k => signLaw n)] <
      Var[average k (normalSample A); Measure.pi (fun _ : Fin k => normalLaw n)] := by
    rw [vr, hvg]
    calc
      _ = 2 / (k : ℝ) * (2 * upperSum (fun i j => A i j ^ 2)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by linarith) hscale
  have hvle := hvg.le.trans
    ((mul_le_mul_of_nonneg_left hsq hscale.le).trans_eq (mul_assoc ..).symm)
  refine ⟨er, eg, vr, hvlt, hvg.trans (by rw [hf, htr]), by simpa [sq] using hvg,
    hvle, (one_le_div hN).2 hNt, (div_le_iff₀ hN).2 htN, ?_⟩
  intro t ht'
  have hr : MemLp (average k (signSample A)) 2 (Measure.pi fun _ : Fin k => signLaw n) :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 .of_finite
  have hg : Measurable (average k (normalSample A)) := by
    change Measurable (fun x : Fin k → Fin n → ℝ => (k : ℝ)⁻¹ * ∑ b, x b ⬝ᵥ A *ᵥ x b)
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hg' := memLp_two_of_variance_ne_zero hg.aestronglyMeasurable
    (hvg.trans_ne (ne_of_gt (mul_pos hscale hpos)))
  exact ⟨relative_tail hr hk ht hN er (hvlt.le.trans hvle) ht',
    relative_tail hg' hk ht hN eg hvle ht'⟩

end ProbabilityTheory.TraceSampling
