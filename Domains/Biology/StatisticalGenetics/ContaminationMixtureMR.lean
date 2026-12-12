/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import MathlibExt.Probability.Statistics.GaussianLikelihoodComparison

/-!
# Contamination mixture estimation for Mendelian randomization

The input is on the ratio-estimate scale, with fixed known standard errors. Each variant's
binary label selects one of two normalized Gaussian densities; this is not marginalization
with a prior mixing weight. Global maximizers are retained as a set, without a uniqueness
assumption. The confidence set inverts the strict likelihood-ratio rejection criterion;
no finite-sample or asymptotic coverage claim is made.

Reference: S. Burgess, C. N. Foley, E. Allara, J. R. Staley and J. M. M. Howson,
“A robust and efficient method for Mendelian randomization with hundreds of genetic variants”,
Nature Communications 11, 376 (2020), https://doi.org/10.1038/s41467-019-14156-4.
-/

@[expose] public section

open ProbabilityTheory Real
open scoped NNReal

namespace MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- A contamination mixture fit takes observed ratio estimates, their fixed positive standard
errors, and a fixed positive standard deviation for the invalid estimands about zero.

Sources: Burgess et al. (2020), Methods, Eqs. (5)–(6), doi:10.1038/s41467-019-14156-4. -/
structure ContaminationMixture (ι : Type*) where
  /-- The observed variant-specific ratio estimates on the causal-effect scale.

Sources: Burgess et al. (2020), Methods, Eqs. (1), (5). -/
  ratio : ι → ℝ
  /-- The fixed, known standard errors of the ratio estimates. For the first-order association
  regression interpretation, `se j = seY j / |βX j|`, with nonzero exposure association `βX j`
  and positive outcome-association standard error `seY j`.

Sources: Burgess et al. (2020), Methods, Eqs. (2), (5). -/
  se : ι → ℝ≥0
  /-- Each reported standard error is strictly positive, so the valid density is nondegenerate.

Sources: Burgess et al. (2020), Methods, Eq. (8), Gaussian denominators. -/
  se_pos : ∀ j, 0 < se j
  /-- The fixed dispersion `ψ`, the standard deviation of invalid estimands about zero.

Sources: Burgess et al. (2020), Methods, Eq. (6). -/
  dispersion : ℝ≥0
  /-- The dispersion is strictly positive.

Sources: Burgess et al. (2020), Methods, “Contamination mixture method”, Eq. (6). -/
  dispersion_pos : 0 < dispersion

namespace ContaminationMixture

variable {ι : Type*} (D : ContaminationMixture ι)

/-- For variant `j` with fixed positive standard error `s`, its valid contribution at `θ` is
 the `N(θ,s²)` density at its observed ratio estimate.

Sources: Burgess et al. (2020), Methods, Eqs. (5), (8). -/
noncomputable def validDensity (θ : ℝ) (j : ι) : ℝ :=
  gaussianPDFReal θ (D.se j ^ 2) (D.ratio j)

/-- For variant `j` with fixed positive standard error `s` and positive dispersion `ψ`, the
 invalid contribution is the `N(0,ψ²+s²)` density at its ratio estimate, independent of `θ`.

Sources: Burgess et al. (2020), Methods, Eqs. (6), (8). -/
noncomputable def invalidDensity (j : ι) : ℝ :=
  gaussianPDFReal 0 (D.dispersion ^ 2 + D.se j ^ 2) (D.ratio j)

private theorem valid_pos (θ : ℝ) (j : ι) : 0 < D.validDensity θ j :=
  gaussianPDFReal_pos _ _ _ (pow_ne_zero _ (D.se_pos j).ne')

private theorem invalid_var_pos (j : ι) : 0 < D.dispersion ^ 2 + D.se j ^ 2 :=
  add_pos_of_pos_of_nonneg (pow_pos D.dispersion_pos _) (sq_nonneg _)

private theorem invalid_pos (j : ι) : 0 < D.invalidDensity j :=
  gaussianPDFReal_pos _ _ _ (D.invalid_var_pos j).ne'

/-- For fixed `θ`, positive standard errors and positive dispersion, select variant `j` as
 valid exactly when its valid density strictly exceeds its invalid density; a tie selects false.

Sources: Burgess et al. (2020), Methods, paragraph after Eq. (8). -/
noncomputable def selected (θ : ℝ) (j : ι) : Bool :=
  decide (D.invalidDensity j < D.validDensity θ j)

/-- At fixed `θ`, a variant with observed ratio `r`, standard error `s > 0`, and invalid
 variance `w = ψ²+s²` (`ψ > 0`) is selected exactly when `(r-θ)²/s² < r²/w + log(w/s²)`.
 The strict boundary leaves ties out of the selected set.

Sources: derived from Burgess et al. (2020), Methods, Eqs. (5)–(8) and their selection rule. -/
theorem selected_eq_true_iff (θ : ℝ) (j : ι) :
    D.selected θ j = true ↔ (D.ratio j - θ) ^ 2 / (D.se j : ℝ) ^ 2 <
      D.ratio j ^ 2 / ((D.dispersion : ℝ) ^ 2 + (D.se j : ℝ) ^ 2) +
        log (((D.dispersion : ℝ) ^ 2 + (D.se j : ℝ) ^ 2) / (D.se j : ℝ) ^ 2) := by
  unfold selected
  rw [decide_eq_true_eq]
  simpa only [validDensity, invalidDensity, sub_zero, NNReal.coe_add, NNReal.coe_pow] using
    gaussianPDFReal_lt_iff_standardized_sq
      θ 0 (D.ratio j) (pow_pos (D.se_pos j) 2) (D.invalid_var_pos j)

private theorem selected_at_ratio (j : ι) : D.invalidDensity j < D.validDensity (D.ratio j) j := by
  have hs : 0 < (D.se j : ℝ) := D.se_pos j
  have hp : 0 < (D.dispersion : ℝ) := D.dispersion_pos
  have hr : 1 < ((D.dispersion : ℝ) ^ 2 + (D.se j : ℝ) ^ 2) / (D.se j : ℝ) ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hs), one_mul]
    linarith [sq_pos_of_pos hp]
  have h := (D.selected_eq_true_iff (D.ratio j) j).2 (by
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact add_pos_of_nonneg_of_pos (by positivity) (log_pos hr))
  simpa [selected] using h

variable [Fintype ι]

/-- With finitely many variants, positive standard errors and positive dispersion, the likelihood
 for effect `θ` and binary assignment `z` is the product of the valid densities where `z` is
 true and the invalid densities elsewhere. The empty product is one.

Sources: Burgess et al. (2020), Methods, Eqs. (7)–(8). -/
noncomputable def likelihood (θ : ℝ) (z : ι → Bool) : ℝ :=
  ∏ j, if z j then D.validDensity θ j else D.invalidDensity j

/-- For a finite sample with positive standard errors and dispersion, the profile at `θ` is
 the product over variants of the larger valid or invalid density. The empty profile is one.

Sources: Burgess et al. (2020), Methods, profiling rule after Eq. (8). -/
noncomputable def profileLikelihood (θ : ℝ) : ℝ :=
  ∏ j, max (D.validDensity θ j) (D.invalidDensity j)

private theorem likelihood_pos (θ : ℝ) (z : ι → Bool) : 0 < D.likelihood θ z := by
  apply Finset.prod_pos
  intro j _
  split <;> first | exact D.valid_pos _ _ | exact D.invalid_pos _

/-- For every candidate effect and assignment on finitely many variants with positive standard
 errors and dispersion, the assigned likelihood is at most the product profile.

Sources: Burgess et al. (2020), Methods, maximization following Eq. (8). -/
theorem likelihood_le_profile (θ : ℝ) (z : ι → Bool) :
    D.likelihood θ z ≤ D.profileLikelihood θ := by
  apply Finset.prod_le_prod₀
  · intro j _
    split <;> first | exact (D.valid_pos _ _).le | exact (D.invalid_pos _).le
  · intro j _
    split <;> first | exact le_max_left _ _ | exact le_max_right _ _

/-- For fixed `θ`, positive standard errors and dispersion, the strict classification attains
 the profile on any finite sample, including ties (which it classifies as invalid).

Sources: Burgess et al. (2020), Methods, maximization following Eq. (8). -/
theorem likelihood_selected (θ : ℝ) : D.likelihood θ (D.selected θ) = D.profileLikelihood θ := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : D.invalidDensity j < D.validDensity θ j
  · simp [selected, h, max_eq_left h.le]
  · simp [selected, h, max_eq_right (le_of_not_gt h)]

/-- For a finite sample with positive standard errors and dispersion, a binary assignment
 attains the profile at `θ` exactly when every assigned density is at least its alternative.
 Thus either label is allowed on a tie, and no loss on one variant can be offset on another.

Sources: derived from Burgess et al. (2020), Methods, maximization following Eq. (8). -/
theorem likelihood_eq_profile_iff (θ : ℝ) (z : ι → Bool) :
    D.likelihood θ z = D.profileLikelihood θ ↔ ∀ j, if z j then
      D.invalidDensity j ≤ D.validDensity θ j else D.validDensity θ j ≤ D.invalidDensity j := by
  let f := fun j => if z j then D.validDensity θ j else D.invalidDensity j
  let g := fun j => max (D.validDensity θ j) (D.invalidDensity j)
  have hpos (j : ι) : 0 < f j := by
    dsimp [f]
    split <;> first | exact D.valid_pos _ _ | exact D.invalid_pos _
  have hle (j : ι) : f j ≤ g j := by
    dsimp [f, g]
    split <;> first | exact le_max_left _ _ | exact le_max_right _ _
  change (∏ j, f j) = (∏ j, g j) ↔ _
  calc (∏ j, f j) = (∏ j, g j) ↔ ∀ j, f j = g j := by
        constructor
        · intro h j
          by_contra hne
          exact (Finset.prod_lt_prod₀ (fun k _ => hpos k) (fun k _ => hle k)
            ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hle j) hne⟩).ne h
        · intro h
          exact Finset.prod_congr rfl fun j _ => h j
    _ ↔ _ := forall_congr' fun j => by
      cases hj : z j <;> simp [f, g, hj, eq_comm (a := D.validDensity θ j),
        eq_comm (a := D.invalidDensity j)]

/-- For finite data with positive standard errors and dispersion, `log Lp(θ)` is a sum of the
 pointwise maxima of the two component log densities, including both normalizing constants.

Sources: derived from Burgess et al. (2020), Methods, Eqs. (7)–(8). -/
theorem log_profileLikelihood (θ : ℝ) :
    log (D.profileLikelihood θ) =
      ∑ j, max (log (D.validDensity θ j)) (log (D.invalidDensity j)) := by
  unfold profileLikelihood
  rw [log_prod fun j _ => ((D.valid_pos θ j).trans_le (le_max_left _ _)).ne']
  apply Finset.sum_congr rfl
  intro j _
  rcases le_total (D.validDensity θ j) (D.invalidDensity j) with h | h
  · rw [max_eq_right h, max_eq_right (log_le_log (D.valid_pos θ j) h)]
  · rw [max_eq_left h, max_eq_left (log_le_log (D.invalid_pos j) h)]

omit [Fintype ι] in
private theorem validDensity_le_of_sq_le {a b : ℝ} (j : ι)
    (h : (D.ratio j - b) ^ 2 ≤ (D.ratio j - a) ^ 2) : D.validDensity a j ≤ D.validDensity b j := by
  unfold validDensity gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)

/-- For finite data with positive standard errors and dispersion, moving from `a` to `b` cannot
 lower the profile if no variant's squared residual increases. No global monotonicity in the
 candidate effect is assumed.

Sources: derived from Burgess et al. (2020), Methods, Eqs. (5)–(8). -/
theorem profileLikelihood_mono_of_residuals {a b : ℝ}
    (h : ∀ j, (D.ratio j - b) ^ 2 ≤ (D.ratio j - a) ^ 2) :
    D.profileLikelihood a ≤ D.profileLikelihood b := by
  apply Finset.prod_le_prod₀
  · exact fun j _ => (D.valid_pos a j).le.trans (le_max_left _ _)
  · exact fun j _ => max_le_max_right _ (D.validDensity_le_of_sq_le j (h j))

/-- For every effect in a finite sample with positive standard errors and dispersion, the
 all-invalid likelihood bounds the profile below; the product of the valid densities at their
 individual peaks bounds it above. Both bounds are independent of the candidate effect.

Sources: derived from Burgess et al. (2020), Methods, Eqs. (5)–(8). -/
theorem profileLikelihood_bounds (θ : ℝ) :
    (∏ j, D.invalidDensity j) ≤ D.profileLikelihood θ ∧
      D.profileLikelihood θ ≤ ∏ j, D.validDensity (D.ratio j) j := by
  constructor
  · exact Finset.prod_le_prod₀ (fun j _ => (D.invalid_pos j).le) (fun j _ => le_max_right _ _)
  · apply Finset.prod_le_prod₀ (fun j _ => (D.valid_pos θ j).le.trans (le_max_left _ _))
    intro j _
    exact max_le (D.validDensity_le_of_sq_le j (by simp [sq_nonneg])) (D.selected_at_ratio j).le

/-- With a finite set of variants and fixed positive standard errors and dispersion, the profile
 is continuous on the real line, also where the selected assignment changes.

Sources: Burgess et al. (2020), Methods, paragraph after Eq. (9). -/
theorem continuous_profileLikelihood : Continuous D.profileLikelihood := by
  unfold profileLikelihood validDensity gaussianPDFReal
  fun_prop

/-- For a binary assignment on finitely many variants with positive standard errors, the fitted
 effect is the inverse-variance weighted mean of the valid ratios: regress their ratios on one,
 with zero regressor and response on invalid variants. An empty selection returns zero.

Sources: derived from Burgess et al. (2020), Methods, Eqs. (3)–(5), (7)–(8). -/
noncomputable def assignedIVW (z : ι → Bool) : ℝ :=
  ivw (fun j => if z j then 1 else 0) (fun j => if z j then D.ratio j else 0) (fun j => D.se j)

private theorem log_likelihood_decomposition (z : ι → Bool) (θ : ℝ) :
    log (D.likelihood θ z) =
      (∑ j, if z j then log (D.validDensity (D.ratio j) j) else log (D.invalidDensity j)) -
        weightedSSR (fun j => if z j then 1 else 0) (fun j => if z j then D.ratio j else 0)
          (fun j => D.se j) θ / 2 := by
  unfold likelihood weightedSSR
  rw [log_prod, Finset.sum_div, ← Finset.sum_sub_distrib]
  · apply Finset.sum_congr rfl
    intro j _
    cases h : z j with
    | false => simp [h]
    | true =>
      simp only [h, ↓reduceIte, mul_one]
      have hs := pow_pos (D.se_pos j) 2
      have e := two_mul_log_gaussianPDFReal_sub θ (D.ratio j) (D.ratio j) hs hs
      have hpos : 0 < (D.se j : ℝ) := D.se_pos j
      have hne := (sq_pos_of_pos hpos).ne'
      simp only [NNReal.coe_pow, div_self hne, log_one, sub_self, zero_pow (by decide : 2 ≠ 0),
        zero_div, add_zero, zero_sub] at e
      unfold validDensity
      linarith
  · intro j _
    split <;> first | exact (D.valid_pos _ _).ne' | exact (D.invalid_pos _).ne'

private theorem likelihood_le_fit (θ : ℝ) (z : ι → Bool) :
    D.likelihood θ z ≤ D.likelihood (D.assignedIVW z) z := by
  apply (log_le_log_iff (D.likelihood_pos _ _) (D.likelihood_pos _ _)).mp
  rw [D.log_likelihood_decomposition, D.log_likelihood_decomposition]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (ivw_le_weightedSSR _ _ _ θ) (by norm_num)) _

/-- With finitely many ratio estimates and positive standard errors and dispersion, fixing all
 labels to valid reduces maximum likelihood to the ordinary inverse-variance-weighted mean
 of the ratios (`ivw` with unit regressor). This does not assume the free labels are all valid.

Sources: derived from Burgess et al. (2020), Methods, Eqs. (3), (5), (7)–(8). -/
theorem allValid_le_ivw (θ : ℝ) : D.likelihood θ (fun _ => true) ≤
    D.likelihood (ivw (fun _ => 1) D.ratio (fun j => D.se j)) (fun _ => true) := by
  simpa [assignedIVW] using D.likelihood_le_fit θ (fun _ => true)

/-- For finite data with fixed positive standard errors and dispersion, the contamination mixture
 estimates are all real `θ` maximizing the profile over the entire real line; ties are retained.

Sources: Burgess et al. (2020), Methods, paragraph preceding Eq. (9). -/
def estimates : Set ℝ := {θ | ∀ t, D.profileLikelihood t ≤ D.profileLikelihood θ}

/-- For any finite sample with positive standard errors and dispersion the profile attains its
 maximum, even for no variants. One may maximize over the finitely many assignments' fitted
 values, since fixing an assignment is weighted least squares on its valid variants.

Sources: derived from Burgess et al. (2020), Methods, Eqs. (3), (5)–(8). -/
theorem estimates_nonempty : D.estimates.Nonempty := by
  classical
  obtain ⟨z, _, hz⟩ := (Finset.univ : Finset (ι → Bool)).exists_max_image
    (fun z => D.likelihood (D.assignedIVW z) z) Finset.univ_nonempty
  refine ⟨D.assignedIVW z, fun t => ?_⟩
  calc D.profileLikelihood t = D.likelihood t (D.selected t) := (D.likelihood_selected t).symm
    _ ≤ D.likelihood (D.assignedIVW (D.selected t)) (D.selected t) := D.likelihood_le_fit _ _
    _ ≤ D.likelihood (D.assignedIVW z) z := hz _ (Finset.mem_univ _)
    _ ≤ D.profileLikelihood (D.assignedIVW z) := D.likelihood_le_profile _ _

/-- If all variants are selected at some global profile maximizer for a finite sample with
 positive standard errors and dispersion, the usual inverse-variance-weighted ratio mean is
 itself a global profile maximizer. No uniqueness or converse is asserted.

Sources: derived from Burgess et al. (2020), Methods, Eqs. (3), (5)–(8). -/
theorem ivw_mem_estimates_of_all_selected {θ : ℝ} (hθ : θ ∈ D.estimates)
    (h : ∀ j, D.selected θ j = true) :
    ivw (fun _ => 1) D.ratio (fun j => D.se j) ∈ D.estimates := by
  intro t
  calc D.profileLikelihood t ≤ D.profileLikelihood θ := hθ t
    _ = D.likelihood θ (fun _ => true) := by rw [← D.likelihood_selected θ, funext h]
    _ ≤ _ := (D.allValid_le_ivw θ).trans (D.likelihood_le_profile _ _)

/-- For finite data with positive standard errors and dispersion, a fitted maximizer `m` and a
 supplied residual standard error `φ` from its selected valid variants, the nominal 95% set is
 the non-rejection region `2(log Lp(m) - log Lp(θ)) ≤ max(1,φ²) χ²₁,₀.₉₅`. Take `φ = 1`
 for the unadjusted set. The formula is defined for any reference `m` and any real `φ`.

Sources: inversion of the strict inequality in Burgess et al. (2020), Methods, Eq. (9),
with the overdispersion adjustment in the paragraph following that equation. -/
noncomputable def confidenceSet (m φ : ℝ) : Set ℝ :=
  {θ | 2 * (log (D.profileLikelihood m) - log (D.profileLikelihood θ)) ≤
    max 1 (φ ^ 2) * chiSquareCriticalValue 1 (1 / 20)}

/-- For a reference fit `m`, positive standard errors and dispersion, refit the IVW regression
 on just the variants selected at `m`. If their number `k` is at least two, return the nominal
 confidence set with residual standard error `sqrt(weighted SSR / (k-1))` from this ratio-scale
 regression. It agrees with regression of the outcome associations on the exposure
 associations when `ratio j = βY j / βX j` and the first-order `se j = seY j / |βX j|` for
 nonzero `βX j` and positive `seY j` on the selected variants.
 If `k < 2`, return `none`: there is no positive residual degree of freedom for this estimate.
 The adjusted cutoff does not refit the profile or reclassify variants.

Sources: Burgess et al. (2020), Methods, Eq. (4) and the overdispersion adjustment after Eq. (9);
the positive-residual-degrees-of-freedom domain is made explicit here. -/
noncomputable def adjustedConfidenceSet (m : ℝ) : Option (Set ℝ) :=
  let z := D.selected m
  let k := (Finset.univ.filter fun j => z j = true).card
  let q := weightedSSR (fun j => if z j then 1 else 0) (fun j => if z j then D.ratio j else 0)
    (fun j => D.se j) (D.assignedIVW z)
  if 2 ≤ k then some (D.confidenceSet m (sqrt (q / (k - 1 : ℝ)))) else none

end ContaminationMixture

end MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
