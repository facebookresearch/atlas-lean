/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.NegativeGREML.Model
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Profile likelihood and the uncancelled heritability score -/

open Set
open MathlibExt.Biology.StatisticalGenetics.GREMLREML (spectralLogLik)

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.NegativeGREML

variable {ι : Type*} [Fintype ι]

private theorem mean_add (u v : ι → ℝ) : mean (fun i => u i + v i) = mean u + mean v := by
  simp [mean, Finset.sum_add_distrib, add_div]

private theorem mean_mul_left (a : ℝ) (u : ι → ℝ) : mean (fun i => a * u i) = a * mean u := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

private theorem mean_const [Nonempty ι] (a : ℝ) : mean (fun _ : ι => a) = a := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, hn]

private theorem cov_affine_left [Nonempty ι] (a b : ℝ) (u v : ι → ℝ) :
    covariance (fun i => a + b * u i) v = b * covariance u v := by
  unfold covariance
  simp only [add_mul, mul_assoc, mean_add, mean_mul_left, mean_const]
  ring

private theorem cov_mul_right (a : ℝ) (u v : ι → ℝ) :
    covariance u (fun i => a * v i) = a * covariance u v := by
  unfold covariance
  rw [show (fun i => u i * (a * v i)) = fun i => a * (u i * v i) by funext i; ring]
  rw [mean_mul_left, mean_mul_left]
  ring

/-- The log-likelihood as a function of total variance `s`: the log determinant separates
into the sum of log shapes and `n * log s`, and the quadratic term is `n * profileScale / s`.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (2)–(4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

This is the spectral likelihood after factoring the same positive scale out of every variance. -/
theorem logLikelihood_decompose (d z : ι → ℝ) (s ψ : ℝ) (hs : 0 < s)
    (hψ : ∀ i, 0 < shape d ψ i) :
    logLikelihood d z (s, ψ) =
      -(Fintype.card ι / 2 * Real.log (2 * Real.pi)) -
      ((Fintype.card ι : ℝ) * Real.log s + ∑ i, Real.log (shape d ψ i)) / 2 -
      (∑ i, weightedSquare d z ψ i) / s / 2 := by
  unfold logLikelihood spectralLogLik
  simp only [contrastVar_components]
  have hlog (i : ι) : Real.log (s * shape d ψ i) =
      Real.log s + Real.log (shape d ψ i) := Real.log_mul hs.ne' (hψ i).ne'
  simp_rw [hlog, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hS : (∑ i, z i ^ 2 / (s * shape d ψ i)) = (∑ i, weightedSquare d z ψ i) / s := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold weightedSquare
    rw [div_div, mul_comm]
  rw [hS]

/-- At fixed heritability, the likelihood is maximized over positive scales at the
mean of the normalized squared coordinates, provided that mean is positive.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4), precision estimate](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The global scale comparison follows from `log r ≤ r - 1`, for `r = profileScale / s`. -/
theorem logLikelihood_le_profile [Nonempty ι] (d z : ι → ℝ) (s ψ : ℝ) (hs : 0 < s)
    (hψ : ∀ i, 0 < shape d ψ i) (hW : 0 < profileScale d z ψ) :
    logLikelihood d z (s, ψ) ≤ logLikelihood d z (profileScale d z ψ, ψ) := by
  let N : ℝ := Fintype.card ι
  let W := profileScale d z ψ
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hS : ∑ i, weightedSquare d z ψ i = N * W := by
    unfold W profileScale mean N
    field_simp [hN.ne']
  rw [logLikelihood_decompose d z s ψ hs hψ, logLikelihood_decompose d z W ψ hW hψ, hS]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hW hs)
  rw [Real.log_div hW.ne' hs.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hN.le
  have hw : W ≠ 0 := hW.ne'
  have hWW : N * W / W = N := by rw [mul_div_assoc, div_self hw, mul_one]
  rw [hWW]
  change N * (Real.log W - Real.log s) ≤ N * (W / s - 1) at h2
  change -(_ : ℝ) - (N * Real.log s + _) / 2 - (N * W / s) / 2 ≤ _
  nlinarith [show N * (W / s) = N * W / s by ring]

/-- Profiled log-likelihood per eigen-direction, up to the constant `-(log(2π)+1)/2`.
This expression is intended only where the shape and profiled scale are positive.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4) and Appendix A, (A1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def profileObjective (d z : ι → ℝ) (ψ : ℝ) : ℝ :=
  -(Real.log (profileScale d z ψ) + mean (fun i => Real.log (shape d ψ i))) / 2

/-- The profile objective is the actual likelihood at the maximizing scale, after
removing the constant and dividing by sample size.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4) and Appendix A, (A1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The equality follows by substituting the scale in the separated likelihood. -/
theorem logLikelihood_profile_eq [Nonempty ι] (d z : ι → ℝ) (ψ : ℝ)
    (hψ : ∀ i, 0 < shape d ψ i) (hW : 0 < profileScale d z ψ) :
    logLikelihood d z (profileScale d z ψ, ψ) =
      (Fintype.card ι : ℝ) * (profileObjective d z ψ - (Real.log (2 * Real.pi) + 1) / 2) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [logLikelihood_decompose _ _ _ _ hW hψ]
  have hq : (∑ i, weightedSquare d z ψ i) / profileScale d z ψ = Fintype.card ι := by
    have hs : (∑ i, weightedSquare d z ψ i) ≠ 0 := by
      intro h
      have hw := hW.ne'
      rw [profileScale, mean, h, zero_div] at hw
      exact hw rfl
    unfold profileScale mean
    field_simp [hN, hs]
  rw [hq]
  unfold profileObjective mean
  field_simp
  ring

omit [Fintype ι] in
private theorem hasDerivAt_shape (d : ι → ℝ) (i : ι) (ψ : ℝ) :
    HasDerivAt (fun u => shape d u i) (d i - 1) ψ := by
  simpa [shape] using ((hasDerivAt_id ψ).mul_const (d i - 1)).const_add 1

/-- Exact profile score, including at zero signed heritability. No division by `ψ`
is required; the only division outside the variance shapes is by the positive scale.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Appendix A, equation (A1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

Differentiate the log scale and log shapes, and combine the terms into a covariance. -/
theorem hasDerivAt_profileObjective (d z : ι → ℝ) (ψ : ℝ)
    (hψ : ∀ i, 0 < shape d ψ i) (hW : 0 < profileScale d z ψ) :
    HasDerivAt (profileObjective d z) (scoreCov d z ψ / (2 * profileScale d z ψ)) ψ := by
  let w := weightedSquare d z ψ
  let q := slopeWeight d ψ
  have hW' : HasDerivAt (profileScale d z) (-mean (fun i => w i * q i)) ψ := by
    have h (i : ι) : HasDerivAt (fun x => weightedSquare d z x i) (-(w i * q i)) ψ := by
      convert (((hasDerivAt_shape d i ψ).inv (hψ i).ne').const_mul (z i ^ 2)) using 1
      · funext x; simp [weightedSquare, div_eq_mul_inv]
      · unfold w q weightedSquare slopeWeight
        field_simp
    have h' := (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => h i)).div_const
      (Fintype.card ι : ℝ)
    change HasDerivAt (fun x => (∑ i, weightedSquare d z x i) / (Fintype.card ι : ℝ))
      (-mean (fun i => w i * q i)) ψ
    simpa [mean, Finset.sum_neg_distrib, neg_div] using h'
  have hq : HasDerivAt (fun x => mean (fun i => Real.log (shape d x i))) (mean q) ψ := by
    exact (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) =>
      (hasDerivAt_shape d i ψ).log (hψ i).ne')).div_const _
  convert (((hW'.log hW.ne').add hq).neg.div_const 2) using 1
  · rfl
  · unfold scoreCov covariance
    change (mean (fun i => w i * q i) - profileScale d z ψ * mean q) /
      (2 * profileScale d z ψ) = _
    field_simp [hW.ne']
    ring

/-- At an interior local maximum of the profile objective, the true covariance score
vanishes, including at `ψ=0`. This is not asserted at a constrained boundary maximum.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4) and Appendix A, (A1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The result applies the zero-derivative condition to the profile likelihood. -/
theorem scoreCov_eq_zero_of_isLocalMax (d z : ι → ℝ) (ψ : ℝ)
    (hψ : ∀ i, 0 < shape d ψ i) (hW : 0 < profileScale d z ψ)
    (h : IsLocalMax (profileObjective d z) ψ) : scoreCov d z ψ = 0 := by
  exact (div_eq_zero_iff.mp (h.hasDerivAt_eq_zero
    (hasDerivAt_profileObjective d z ψ hψ hW))).resolve_right (mul_ne_zero two_ne_zero hW.ne')

/-- The covariance printed in (4) equals `-ψ*(1-ψ)^2` times the true score covariance.
At zero it vanishes for every data vector, so it is not a sufficient stationarity test.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The factor is derived by writing the old weights as an affine function of the slope weights. -/
theorem paper_covariance_factor [Nonempty ι] (d z : ι → ℝ) (ψ : ℝ)
    (hψ : ∀ i, shape d ψ i ≠ 0) :
    covariance (fun i => (1 - ψ) / shape d ψ i)
      (fun i => ((1 - ψ) / shape d ψ i) * z i ^ 2) = -ψ * (1 - ψ) ^ 2 * scoreCov d z ψ := by
  have h₁ : (fun i => (1 - ψ) / shape d ψ i) =
      fun i => (1 - ψ) + (-ψ * (1 - ψ)) * slopeWeight d ψ i := by
    funext i
    have hi := hψ i
    unfold slopeWeight shape at hi ⊢
    field_simp
    ring
  have h₂ : (fun i => ((1 - ψ) / shape d ψ i) * z i ^ 2) =
      fun i => (1 - ψ) * weightedSquare d z ψ i := by
    funext i
    unfold weightedSquare
    ring
  rw [h₁, h₂, cov_affine_left, cov_mul_right]
  unfold scoreCov covariance
  simp_rw [mul_comm (slopeWeight d ψ _) (weightedSquare d z ψ _)]
  ring

/-- At zero heritability the profile score covariance is exactly the covariance of
squared phenotypes with the eigenvalues. Subtracting one from each eigenvalue does
not affect this covariance.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (A1) and (A3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

This derives the finite score at zero without cancelling a factor of `ψ`. -/
theorem scoreCov_zero [Nonempty ι] (d z : ι → ℝ) :
    scoreCov d z 0 = covariance (fun i => z i ^ 2) d := by
  have hw : weightedSquare d z 0 = fun i => z i ^ 2 := by
    funext i
    simp [weightedSquare, shape]
  have hs : slopeWeight d 0 = fun i => d i - 1 := by
    funext i
    simp [slopeWeight, shape]
  rw [scoreCov, hw, hs]
  unfold covariance mean
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  ring

/-- The printed precision estimate matches the positive profiled total scale away
from zero residual variance. The normalizing factor `(1-ψ)` belongs to precision,
not to the regularized score covariance.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

Factor `(1-ψ)` out of the sum and substitute the definition of `profileScale`. -/
theorem precision_of_profile (d z : ι → ℝ) (ψ : ℝ) :
    (Fintype.card ι : ℝ) / (∑ i, ((1 - ψ) / shape d ψ i) * z i ^ 2) =
      ((1 - ψ) * profileScale d z ψ)⁻¹ := by
  have h (i : ι) : ((1 - ψ) / shape d ψ i) * z i ^ 2 =
      (1 - ψ) * weightedSquare d z ψ i := by
    unfold weightedSquare
    ring
  simp_rw [h, ← Finset.mul_sum]
  unfold profileScale mean
  rw [← mul_div_assoc, inv_div]

end Domains.Biology.StatisticalGenetics.NegativeGREML
