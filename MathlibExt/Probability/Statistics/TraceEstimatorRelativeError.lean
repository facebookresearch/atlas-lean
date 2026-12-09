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
import MathlibExt.Probability.MonteCarloRate

/-!
# Relative error of stochastic trace estimates

Martinsson and Tropp, *Randomized numerical linear algebra: foundations and algorithms*,
Acta Numerica 29 (2020), §§2.6, 4.2–4.3, Examples 4.1, 4.2 and 4.4.
https://doi.org/10.1017/S0962492920000021
The two independent-probe schemes have the same mean. Their variances differ by exactly
the contribution of the squared diagonal entries, which is positive for nonzero PSD input.

Primary sources: M. F. Hutchinson, *A stochastic estimator of the trace of the influence matrix
for Laplacian smoothing splines*, Comm. Statist. Simulation Comput. 18 (1989), 1059–1076,
https://doi.org/10.1080/03610918908812806; D. A. Girard, *A fast “Monte-Carlo cross-validation”
procedure for large least squares problems with noisy data*, Numer. Math. 56 (1989), 1–23,
https://doi.org/10.1007/BF01395775.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory.TraceSampling

open MeasureTheory Matrix BooleanCube
open scoped ProbabilityTheory

variable {n k : ℕ}

/-- **Law of a standard Gaussian probe.** On `Fin n → ℝ`, `normalLaw n` is the product
`⊗ᵢ N(0,1)` of the `n` standard real Gaussian coordinate laws.

Source: Girard (1989), doi:10.1007/BF01395775. -/
abbrev normalLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- **One real quadratic probe.** For a real `n × n` matrix `A` and a vector `x : Fin n → ℝ`,
`normalSample A x = xᵀ A x`. The definition does not impose a law on `x`.

Source: Girard (1989), doi:10.1007/BF01395775. -/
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
/-- **Variance and relative error of the sign and Gaussian trace estimates.** Let `A` be a
nonzero real positive semidefinite `n × n` matrix. For `k > 0`, let `R` and `G` each average
`zᵀ A z` over `k` independent probes: independent fair signs for `R`, independent standard
normal coordinates for `G`. Both means equal `tr A`. Their variances satisfy
`Var R = (4/k) ∑_{i<j} Aᵢⱼ² < Var G = (2/k) ‖A‖_F² = (2/k) tr(A²) ≤ (2/k) ‖A‖₂ tr A`,
where `‖·‖_F` is the Frobenius norm and `‖·‖₂` the Euclidean operator norm. The intrinsic
dimension `r = tr A / ‖A‖₂` satisfies `1 ≤ r ≤ rank A`. For each `t > 0` and either estimate
`X` under its own product law, `P(|X − tr A| ≥ t tr A) ≤ 2/(k r t²)`.

Source: Hutchinson (1989), doi:10.1080/03610918908812806 (sign probes); Girard (1989),
doi:10.1007/BF01395775 (Gaussian probes); Martinsson and Tropp, §§2.6, 4.2–4.3, Examples
4.1, 4.2 and 4.4 (dimension and error bounds). -/
theorem trace_estimator_relative_error {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hne : A ≠ 0) (hk : 0 < k) :
    let R := fun x : Fin k → BoolCube n => (∑ b, signSample A (x b)) / (k : ℝ)
    let G := fun x : Fin k → Fin n → ℝ => (∑ b, normalSample A (x b)) / (k : ℝ)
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
  intro R G P Q N r
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hs := hA.isHermitian.isSymm
  have hd := hA.sum_sq_diag_pos hne
  have hf := frobenius_norm_sq_eq_sum_sq A
  have htr := hs.trace_mul_self_eq_sum_sq
  have he := sum_split (fun i j => A i j ^ 2) (fun i j => by rw [hs.apply i j])
  have hns : 0 ≤ upperSum (fun i j => A i j ^ 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 < (A * A).trace := by linarith
  have hN : 0 < N := spectral_norm_pos hne
  have hNt : N ≤ A.trace := hA.l2_opNorm_le_trace
  have htN : A.trace ≤ A.rank * N := hA.trace_le_rank_mul_l2_opNorm
  have hsq : (A * A).trace ≤ N * A.trace := hA.trace_mul_self_le_l2_opNorm_mul_trace
  have ht := hN.trans_le hNt
  obtain ⟨er, vr⟩ : (∫ x, R x ∂P) = A.trace ∧
      Var[R; P] = 4 / k * upperSum (fun i j => A i j ^ 2) := rademacher_moments hs hk
  let Z (b : Fin k) (x : Fin k → Fin n → ℝ) := x b
  have law (b : Fin k) : HasLaw (Z b) (normalLaw n) Q :=
    (measurePreserving_eval (fun _ : Fin k => normalLaw n) b).hasLaw
  have hmeas : Measurable (normalSample A) := by
    unfold normalSample
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hint : Integrable (normalSample A) (normalLaw n) := by
    by_contra hbad
    exact ht.ne ((integral_undef hbad).symm.trans (mean_normalSample A))
  have eg : (∫ x, G x ∂Q) = A.trace := by
    simpa only [Fintype.card_fin] using MathlibExt.Probability.integral_sample_mean
      (X := fun b x => normalSample A (Z b x)) (fun b => (law b).integrable_fun_comp hint)
      (fun b => ((law b).integral_comp hmeas.aestronglyMeasurable).trans (mean_normalSample A))
  have hind : iIndepFun Z Q := iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have vg := ((hutchinson_trace_estimator (κ := Fin n) A Q).2.1 hs).2 k hk Z hind law
  have hscale : 0 < 2 / (k : ℝ) := by positivity
  have hvg : Var[G; Q] = 2 / (k : ℝ) * (A * A).trace := by
    have heq : G = fun x => (k : ℝ)⁻¹ * ∑ b, Z b x ⬝ᵥ A *ᵥ Z b x := by
      funext x
      rw [show G x = (∑ b, Z b x ⬝ᵥ A *ᵥ Z b x) / (k : ℝ) from rfl, div_eq_mul_inv, mul_comm]
    rw [heq, vg]
    ring
  have hvlt : Var[R; P] < Var[G; Q] := by
    rw [vr, hvg]
    calc
      _ = 2 / (k : ℝ) * (2 * upperSum (fun i j => A i j ^ 2)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by linarith) hscale
  have hvle := hvg.le.trans
    ((mul_le_mul_of_nonneg_left hsq hscale.le).trans_eq (mul_assoc ..).symm)
  refine ⟨er, eg, vr, hvlt, hvg.trans (by rw [hf, htr]), by simpa [sq] using hvg,
    hvle, (one_le_div hN).2 hNt, (div_le_iff₀ hN).2 htN, ?_⟩
  intro t ht'
  have hr : MemLp R 2 P :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 .of_finite
  have hg : Measurable G := by
    dsimp only [G]
    fun_prop
  have hg' := memLp_two_of_variance_ne_zero hg.aestronglyMeasurable
    (hvg.trans_ne (ne_of_gt (mul_pos hscale hpos)))
  exact ⟨relative_tail hr hk ht hN er (hvlt.le.trans hvle) ht',
    relative_tail hg' hk ht hN eg hvle ht'⟩

end ProbabilityTheory.TraceSampling
