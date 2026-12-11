/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.KrichevskyTrofimov
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic

/-!
# The Krichevsky–Trofimov mass as an arcsine mixture

The product form of the Krichevsky–Trofimov mass equals the mixture of the Bernoulli likelihoods
$u^s (1 - u)^f$ against the arcsine density $1 / (\pi \sqrt{u (1 - u)})$ on $[0, 1]$.

## Main statement

* `MathlibExt.Probability.Statistics.ktMass_eq_integral`.

## References

* R. E. Krichevsky and V. K. Trofimov, *The Performance of Universal Encoding*,
  [publisher record](https://ieeexplore.ieee.org/document/1056331),
  IEEE Trans. Inform. Theory 27, 199–207 (1981). Willems, Shtarkov and Tjalkens attribute the
  binary sequence estimator to this paper in §V (p. 656, reference [5]).
* F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree Weighting Method:
  Basic Properties*, IEEE Trans. Inform. Theory 41(3), 653–664 (1995), DOI 10.1109/18.382012,
  [authors’ university copy](https://pure.tue.nl/ws/files/1383848/Metis122608.pdf), §V,
  Definition 4, (8), and Lemma 1, p. 656.
* A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*, 29th Annual
  Conference on Learning Theory (COLT 2016), Proceedings of Machine Learning Research 49 (2016),
  pp. 998–1027, <https://proceedings.mlr.press/v49/garivier16a.pdf>, §4, Lemma 11 (PDF p. 10 of
  30) and Appendix C.1 (PDF p. 26 of 30).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics

private lemma kt_Gamma_nat_add_half (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) = Real.sqrt Real.pi * ∏ i ∈ Finset.range k, ((i : ℝ) + 1 / 2) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.range_zero, Finset.prod_empty, mul_one]
    exact Real.Gamma_one_half_eq
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ,
      show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    ring

private lemma kt_natCast_sub_half_ne_zero (k : ℕ) : (k : ℝ) - 1 / 2 ≠ 0 := by
  intro h
  have h2 : (2 : ℝ) * k = 1 := by linarith
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

private lemma kt_integrand_eq (s f : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ^ s * (1 - u) ^ f / (Real.pi * Real.sqrt (u * (1 - u)))
      = u ^ ((s : ℝ) + 1 / 2 - 1) * (1 - u) ^ ((f : ℝ) + 1 / 2 - 1) / Real.pi := by
  rw [show (s : ℝ) + 1 / 2 - 1 = (s : ℝ) - 1 / 2 by ring,
    show (f : ℝ) + 1 / 2 - 1 = (f : ℝ) - 1 / 2 by ring]
  obtain ⟨hu0, hu1⟩ := hu
  rcases eq_or_lt_of_le hu0 with rfl | hu0
  · rw [Real.zero_rpow (kt_natCast_sub_half_ne_zero s)]
    simp
  rcases eq_or_lt_of_le hu1 with rfl | hu1
  · rw [sub_self, Real.zero_rpow (kt_natCast_sub_half_ne_zero f)]
    simp
  have hv0 : 0 < 1 - u := by linarith
  rw [Real.rpow_sub hu0, Real.rpow_sub hv0, Real.rpow_natCast, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hu0.le]
  have hs : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu0).ne'
  have hv : Real.sqrt (1 - u) ≠ 0 := (Real.sqrt_pos.2 hv0).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

/-- **Krichevsky–Trofimov mass as an arcsine mixture.** For natural numbers $s$ and $f$,
$\mathrm{kt}(s, f) = \int_0^1 u^s (1 - u)^f / (\pi \sqrt{u (1 - u)}) \, du$, where
$\mathrm{kt}(s, f) = \prod_{i < s} (i + \tfrac12) \cdot \prod_{j < f} (j + \tfrac12) / (s + f)!$.

Source: F. M. J. Willems, Y. M. Shtarkov and T. J. Tjalkens, *The Context-Tree Weighting
Method: Basic Properties*, IEEE Trans. Inform. Theory 41(3), 653–664 (1995), DOI 10.1109/18.382012,
[authors’ university copy](https://pure.tue.nl/ws/files/1383848/Metis122608.pdf), §V, p. 656,
Definition 4, (8), for the half-Dirichlet mixture, and Lemma 1(1), (9), for the sequential
probabilities. Here the equal mass is written as a product with the one-count first.

Source: A. Garivier and E. Kaufmann, *Optimal Best Arm Identification with Fixed Confidence*,
29th Annual Conference on Learning Theory (COLT 2016), PMLR 49:998–1027 (2016),
[publisher PDF](https://proceedings.mlr.press/v49/garivier16a.pdf), §4, Lemma 11
(PDF p. 10 of 30) and Appendix C.1 (PDF p. 26 of 30), for the Bernoulli mixture with the
arcsine density in the bandit likelihood argument. -/
theorem ktMass_eq_integral (s f : ℕ) :
    ktMass s f
      = ∫ u in (0 : ℝ)..1, u ^ s * (1 - u) ^ f / (Real.pi * Real.sqrt (u * (1 - u))) := by
  have hα : 0 < (s : ℝ) + 1 / 2 := by positivity
  have hβ : 0 < (f : ℝ) + 1 / 2 := by positivity
  have hB : Complex.betaIntegral ((s : ℝ) + 1 / 2 : ℝ) ((f : ℝ) + 1 / 2 : ℝ)
      = ((∫ u in (0 : ℝ)..1,
          u ^ ((s : ℝ) + 1 / 2 - 1) * (1 - u) ^ ((f : ℝ) + 1 / 2 - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1, Complex.ofReal_cpow (sub_nonneg.2 hu.2),
      Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  have hbeta := ProbabilityTheory.beta_eq_betaIntegralReal _ _ hα hβ
  rw [hB, Complex.ofReal_re] at hbeta
  have hΓn : Real.Gamma (((s : ℝ) + 1 / 2) + ((f : ℝ) + 1 / 2)) = ((s + f).factorial : ℝ) := by
    rw [show ((s : ℝ) + 1 / 2) + ((f : ℝ) + 1 / 2) = ((s + f : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hint : ∫ u in (0 : ℝ)..1, u ^ s * (1 - u) ^ f / (Real.pi * Real.sqrt (u * (1 - u)))
      = (∫ u in (0 : ℝ)..1, u ^ ((s : ℝ) + 1 / 2 - 1) * (1 - u) ^ ((f : ℝ) + 1 / 2 - 1))
        / Real.pi := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact kt_integrand_eq s f hu
  rw [hint, ← hbeta, ProbabilityTheory.beta, kt_Gamma_nat_add_half s, kt_Gamma_nat_add_half f,
    hΓn, ktMass]
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show Real.sqrt Real.pi * (∏ i ∈ Finset.range s, ((i : ℝ) + 1 / 2))
      * (Real.sqrt Real.pi * ∏ i ∈ Finset.range f, ((i : ℝ) + 1 / 2))
      = (Real.sqrt Real.pi * Real.sqrt Real.pi)
        * ((∏ i ∈ Finset.range s, ((i : ℝ) + 1 / 2)) * ∏ i ∈ Finset.range f, ((i : ℝ) + 1 / 2))
      by ring, hpi, eq_div_iff hpi0]
  ring

end MathlibExt.Probability.Statistics
