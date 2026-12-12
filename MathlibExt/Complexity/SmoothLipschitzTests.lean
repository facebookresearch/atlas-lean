/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory Real Metric ContinuousLinearMap
open scoped ContDiff Convolution NNReal
noncomputable section

private abbrev conv (K f : ℝ → ℝ) := K ⋆[lsmul ℝ ℝ,volume] f

private lemma convLip {K f : ℝ → ℝ} {L : ℝ≥0} (cs : HasCompactSupport K)
    (kc : Continuous K) (lip : LipschitzWith L f) :
    LipschitzWith ⟨(∫ t,|K t|)*L,mul_nonneg (integral_nonneg fun _ => abs_nonneg _) L.2⟩
      (conv K f) := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  have integr (z : ℝ) : Integrable (fun t => K t*f (z-t)) :=
    Continuous.integrable_of_hasCompactSupport
      (kc.mul (lip.continuous.comp (continuous_const.sub continuous_id))) cs.mul_right
  change |(∫ t,K t*f (x-t))-(∫ t,K t*f (y-t))|≤ _
  rw [← integral_sub (integr x) (integr y)]; apply (abs_integral_le_integral_abs).trans
  have bound t : |K t*f (x-t)-K t*f (y-t)|≤|K t| *(L*dist x y) := by
    rw [← mul_sub,abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using lip.dist_le_mul (x-t) (y-t)
  have m := integral_mono_of_nonneg (μ := volume)
    (Filter.Eventually.of_forall fun t => abs_nonneg _)
    ((kc.abs.integrable_of_hasCompactSupport cs.abs).mul_const ((L:ℝ)*dist x y))
    (Filter.Eventually.of_forall bound)
  rw [integral_mul_const, ← mul_assoc] at m; exact m

/-- **Smooth tests approximate Lipschitz scores with bounds at every derivative order.**
A sequence of nonnegative constants $C_j$ can be fixed before choosing any real test
$f$, Lipschitz constant $c$, or positive scale $s$. There is a smooth $g$ within $cs$
of $f$ at every point. At every point and each $j\ge0$, the absolute derivative of
order $j+1$ of $g$ is at most $C_jc/s^j$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 11.58, p. 356. It asserts uniform error at most cη and a
bound of order c/η^(k−1) on every positive derivative, with constants depending only on k. The
compactly supported smoothing argument and the particular constants are supplied here. -/
theorem smooth_lipschitz_tests : ∃ C : ℕ → ℝ≥0, ∀ (c : ℝ≥0) (f : ℝ → ℝ), LipschitzWith c f →
    ∀ s : ℝ, 0 < s → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, |g x-f x| ≤ c*s) ∧
      ∀ j x, |iteratedDeriv (j+1) g x| ≤ (C j:ℝ)*c/s^j := by
  let φ : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let K := φ.normed volume; let D j := iteratedDeriv j K
  have smooth : ContDiff ℝ ∞ K := φ.contDiff_normed
  have ds (j : ℕ) : ContDiff ℝ ∞ (D j) := by
    induction j with
    | zero => simpa [D] using smooth
    | succ j ih => rw [show D (j+1)=deriv (D j) from iteratedDeriv_succ]; exact ih.deriv'
  have dc (j : ℕ) : HasCompactSupport (D j) := by
    induction j with
    | zero => simpa [D,K] using φ.hasCompactSupport_normed (μ := volume)
    | succ j ih => simpa only [D,iteratedDeriv_succ] using ih.deriv
  let C j : ℝ≥0 := ⟨∫ t,|D j t|,integral_nonneg fun t => abs_nonneg _⟩
  refine ⟨C,?_⟩; intro c f hf s sp
  let S : ℝ≥0 := ⟨s,sp.le⟩; let F := fun x : ℝ => f (s*x)
  have lip : LipschitzWith (c*S) F := hf.comp (by
    apply LipschitzWith.of_dist_le_mul; intro x y
    simp only [Real.dist_eq, ← mul_sub,abs_mul,abs_of_pos sp]; rfl)
  let H := conv K F
  have hs : ContDiff ℝ ∞ H  :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ smooth lip.continuous.locallyIntegrable
  have it (j : ℕ) : iteratedDeriv j H=conv (D j) F := by
    induction j with
    | zero => simp [H,D]
    | succ j ih =>
      rw [iteratedDeriv_succ,ih]; funext x
      rw [show D (j+1)=deriv (D j) from iteratedDeriv_succ]
      exact ((dc j).hasDerivAt_convolution_left (μ := volume) (lsmul ℝ ℝ)
        ((ds j).of_le (by norm_num)) lip.continuous.locallyIntegrable x).deriv
  refine ⟨fun x => H (s⁻¹*x),hs.comp (contDiff_const.mul contDiff_id),?_,?_⟩
  · intro x; have e : F (s⁻¹*x)=f x := by dsimp [F]; rw [← mul_assoc,mul_inv_cancel₀ sp.ne',one_mul]
    rw [← e]; apply φ.dist_normed_convolution_le lip.continuous.aestronglyMeasurable
    intro y hy; have h := lip.dist_le_mul y (s⁻¹*x)
    have v : dist y (s⁻¹*x)≤1 := hy.le
    exact h.trans (mul_le_of_le_one_right (mul_nonneg c.2 sp.le) v)
  · intro j x
    rw [iteratedDeriv_comp_const_mul (hs.of_le (by simp)),abs_mul,abs_pow,
      abs_of_pos (inv_pos.mpr sp)]
    have b := norm_deriv_le_of_lipschitz (x₀ := s⁻¹*x) (convLip (dc j) (ds j).continuous lip)
    rw [iteratedDeriv_succ,it]; change _ ≤ _; rw [Real.norm_eq_abs] at b
    have t := mul_le_mul_of_nonneg_left b (pow_nonneg (inv_nonneg.mpr sp.le) (j+1))
    apply t.trans_eq; change s⁻¹^(j+1)*((C j:ℝ)*((c:ℝ)*s))=(C j:ℝ)*c/s^j
    rw [inv_pow,pow_succ]; field_simp

end
end MathlibExt.Complexity
