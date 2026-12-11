/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import MathlibExt.Probability.Distributions.CochranTheorem
public import Mathlib.Data.Fintype.Powerset
public import MathlibExt.Probability.Statistics.LikelihoodNewton
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Marked bins and adaptive de-biased deviance for ensemble spike trains

The reference category is silence, not the complement of an individual mark. Both the
full and restricted fits are evaluated on the *same* exponentially weighted observations;
the reduced bias is computed in the free coordinates of the restricted likelihood.

The distributional calculation is separated from its statistical inputs: a Gaussian limit
for the centered, whitened contrast and a negligible quadratic-expansion remainder. These
are not finite-sample properties of a multinomial law or of an arbitrary pair of fits.

## Reference

S. Mukherjee and B. Babadi, *Adaptive modeling and inference of higher-order coordination
in neuronal assemblies: a dynamic greedy estimation approach*, PLoS Comput. Biol. 20 (2024),
e1011605, https://doi.org/10.1371/journal.pcbi.1011605, and S1 Appendix.
-/

@[expose] public section

noncomputable section

namespace MarkedSpiking

open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.LikelihoodNewton Filter
open scoped BigOperators NNReal

/-- A mark for `C` neurons is a nonempty subset of the neuron indices `Fin C`. A bin
contains at most one such mark; `none : Option (Mark C)` denotes no spikes.
Hypotheses:
* `C` is any natural number, including zero.

Sources: Mukherjee and Babadi (2024), S1 Appendix §A.1, before Eq. (1). -/
abbrev Mark (C : ℕ) := {m : Finset (Fin C) // m.Nonempty}

variable {M H : Type*} [Fintype M] [Fintype H]

/-- With a real history vector `x` on finitely many coordinates and coefficient array `θ`,
the logit for mark `m` is its intercept `θ (m, none)` plus the history dot product.
Hypotheses:
* The history coordinates are finite; covariates and coefficients are real.

Sources: Mukherjee and Babadi (2024), Eq. (1); S1 Appendix Eq. (12). -/
def markLogit (θ : M × Option H → ℝ) (x : H → ℝ) (m : M) : ℝ :=
  θ (m, none) + ∑ j, x j * θ (m, some j)

/-- For a finite mark space and finite real logits `u`, the conditional mass of a bin
outcome is the softmax of the extended logits: zero for silence and `u m` for mark `m`.
Thus the denominator is `1 + ∑ m, exp (u m)`, including for an empty mark space.
Hypotheses:
* The mark space is finite and all logits are real.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eqs. (2)–(3). -/
def binMass (u : M → ℝ) (o : Option M) : ℝ := Real.softmax (fun a : Option M => a.elim 0 u) o

/-- For any finite mark space and real logits, every bin outcome has positive mass,
and the mass of silence plus the sum of the mark masses is one.
Hypotheses:
* The mark space is finite and all logits are real.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eqs. (2)–(3); normalization derived here. -/
theorem binMass_normalized (u : M → ℝ) :
    (∀ o, 0 < binMass u o) ∧ binMass u none + ∑ m, binMass u (some m) = 1 := by
  refine ⟨Real.softmax_pos _, ?_⟩
  simpa only [Fintype.sum_option, binMass] using
    Real.sum_softmax (fun a : Option M => a.elim 0 u)

/-- With a finite mark space, finite real logits and positive bin width `Δ`, define each
mark intensity as its mass divided by `Δ`. Its log-odds against silence is its logit;
the ground intensity in the denominator is the sum of all mark intensities.
Hypotheses:
* The mark space is finite and the logits are real.
* The bin width satisfies `0 < Δ`.

Sources: Mukherjee and Babadi (2024), Eq. (1); S1 Appendix Eqs. (1)–(3). -/
theorem log_markIntensity_odds (u : M → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (m : M) :
    let intensity := fun j => binMass u (some j) / Δ
    Real.log ((intensity m * Δ) / (1 - (∑ j, intensity j) * Δ)) = u m := by
  dsimp only
  rw [← Finset.sum_div, div_mul_cancel₀ _ hΔ.ne', div_mul_cancel₀ _ hΔ.ne']
  have h := binMass_normalized u
  rw [show 1 - ∑ j, binMass u (some j) = binMass u none by linarith [h.2],
    Real.log_div (h.1 _).ne' (h.1 _).ne']
  simp only [binMass, Real.log_softmax, Option.elim_some, Option.elim_none]
  ring

/-- For a finite window of observed bins `y`, fixed history covariates `x` in each bin,
and one coefficient array `θ` shared across the window, the conditional window likelihood
is the product of the observed bin masses (empty product one).
Hypotheses:
* Bins and covariates are finite, with the same real coefficient array throughout the window.
* Each observation is silence or exactly one mark in the finite mark space.

Sources: Mukherjee and Babadi (2024), S1 Appendix §A.2, Eq. (6). -/
def windowLikelihood {W : ℕ} (y : Fin W → Option M) (x : Fin W → H → ℝ)
    (θ : M × Option H → ℝ) : ℝ := ∏ t, binMass (markLogit θ (x t)) (y t)

/-- For finitely many marks, covariates and bins and any real coefficient array held fixed
on the window, the log of the product likelihood is the sum of the observed mark logits
(zero for silence) minus the sum of the log normalizers `log (1 + ∑ exp u)`.
Hypotheses:
* The mark and history coordinate spaces are finite.
* The window is finite, with the same coefficients in each conditional factor.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eqs. (5)–(6). -/
theorem log_windowLikelihood {W : ℕ} (y : Fin W → Option M) (x : Fin W → H → ℝ)
    (θ : M × Option H → ℝ) :
    Real.log (windowLikelihood y x θ) = (∑ t, (y t).elim 0 (markLogit θ (x t))) -
      ∑ t, Real.log (1 + ∑ m, Real.exp (markLogit θ (x t) m)) := by
  rw [windowLikelihood, Real.log_prod (fun t _ => ((binMass_normalized _).1 (y t)).ne'),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [binMass, Real.log_softmax, Real.logSumExp, Fintype.sum_option, Option.elim_none,
    Option.elim_some, Real.exp_zero]

/-- For finite windows with common length `W`, marked observations `y`, covariates `x`,
`0 ≤ β < 1`, and candidate `θ`, the adaptive log-likelihood is the sum of the within-window
log-likelihoods at that same candidate, weighted by `(1-β)β^(k-1-i)` in zero-based window
`i < k`. There is no normalization by the finite-horizon mass `1-β^k`.
Hypotheses:
* There are finitely many windows of equal finite length and finite mark and covariate spaces.
* The forgetting factor satisfies `0 ≤ β < 1`.

Sources: Mukherjee and Babadi (2024), Eq. (3); S1 Appendix Eqs. (6)–(7). -/
def adaptiveLogLikelihood {k W : ℕ} (β : Set.Ico (0 : ℝ) 1) (y : Fin k → Fin W → Option M)
    (x : Fin k → Fin W → H → ℝ) (θ : M × Option H → ℝ) : ℝ :=
  (1 - β.val) * ∑ i, β.val ^ (k - 1 - i.val) * Real.log (windowLikelihood (y i) (x i) θ)

/-- With a fixed finite history of `k` windows of `W` marked bins, fixed covariates and
fixed coefficients, the adaptive log-likelihood tends to zero along every sequence of
forgetting factors in `[0,1)` tending to one. This is a finite-history calculation, not a
claim about the distribution of the rescaled deviance in an increasing-history experiment.
Hypotheses:
* The finite data, histories, and candidate coefficients are fixed along the sequence.
* Every forgetting factor lies in `[0,1)`.
* The sequence of forgetting factors tends to one.

Sources: Mukherjee and Babadi (2024), Eq. (3); finite-history consequence derived here. -/
theorem tendsto_adaptiveLogLikelihood_fixed_history {k W : ℕ} (β : ℕ → Set.Ico (0 : ℝ) 1)
    (hβ : Tendsto (fun n => (β n).val) atTop (nhds 1)) (y : Fin k → Fin W → Option M)
    (x : Fin k → Fin W → H → ℝ) (θ : M × Option H → ℝ) :
    Tendsto (fun n => adaptiveLogLikelihood (β n) y x θ) atTop (nhds 0) := by
  let f := fun b : ℝ => (1 - b) * ∑ i : Fin k,
    b ^ (k - 1 - i.val) * Real.log (windowLikelihood (y i) (x i) θ)
  have hf : Continuous f := by unfold f; fun_prop
  simpa [adaptiveLogLikelihood, Function.comp_def, f] using (hf.tendsto 1).comp hβ

/-- At fixed history, the mass of exactly the subset `s` of `C` spiking neurons under
conditional independence is the product of `p c` over firing neurons and `1-p c` over the
others. The expression is a probability for marginal probabilities in `[0,1]`.
Hypotheses:
* The population and subset are finite. The product is defined for any real inputs.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eq. (15). -/
def independentMass {C : ℕ} (p : Fin C → ℝ) (s : Finset (Fin C)) : ℝ :=
  ∏ c, if c ∈ s then p c else 1 - p c

/-- For any subset `s` of a finite population and independent marginal firing probabilities
strictly between zero and one, the log mass ratio of `s` against silence is the sum of the
individual log-odds of the neurons in `s`. For the empty subset this sum is zero.
Hypotheses:
* The population is finite.
* Every marginal firing probability satisfies `0 < p c < 1`.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eqs. (15)–(16). -/
theorem log_independentMass_ratio {C : ℕ} (p : Fin C → ℝ) (hp : ∀ c, p c ∈ Set.Ioo 0 1)
    (s : Finset (Fin C)) : Real.log (independentMass p s / independentMass p ∅) =
      ∑ c ∈ s, Real.log (p c / (1 - p c)) := by
  have hpos (a : Finset (Fin C)) (c : Fin C) : 0 < (if c ∈ a then p c else 1 - p c) := by
    split_ifs <;> first | exact (hp c).1 | exact sub_pos.mpr (hp c).2
  have hprod (a : Finset (Fin C)) : 0 < independentMass p a := Finset.prod_pos fun c _ => hpos a c
  rw [Real.log_div (hprod s).ne' (hprod ∅).ne', independentMass, independentMass,
    Real.log_prod (fun c _ => (hpos s c).ne'), Real.log_prod (fun c _ => (hpos ∅ c).ne'),
    ← Finset.sum_sub_distrib]
  calc _ = ∑ c, if c ∈ s then Real.log (p c / (1 - p c)) else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : c ∈ s <;> simp [hc, Real.log_div (hp c).1.ne' (sub_pos.mpr (hp c).2).ne']
       _ = _ := by rw [← Finset.sum_filter]; simp

/-- In a two-neuron table with cells `a,b,c,d` (silence, singleton 1, singleton 2, pair),
the pair-versus-silence odds equal the product of the fitted marginal odds exactly when
`a=d` or `ad=bc`. Thus the plug-in contrast can vanish even for dependent neurons. The
algebra only needs positive denominators; for a probability table the cells sum to one.
Hypotheses:
* The silent cell `a` is strictly positive.
* The singleton cells `b` and `c` are nonnegative.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eqs. (15)–(17); two-cell-pair algebra
is derived here. -/
theorem pair_odds_eq_independent_iff {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    d / a = ((b + d) / (a + c)) * ((c + d) / (a + b)) ↔ a = d ∨ a * d = b * c := by
  rw [div_mul_div_comm, div_eq_div_iff ha.ne'
    (mul_ne_zero (add_pos_of_pos_of_nonneg ha hc).ne' (add_pos_of_pos_of_nonneg ha hb).ne')]
  have fac : d * ((a + c) * (a + b)) - ((b + d) * (c + d)) * a = (a - d) * (a * d - b * c) :=
    by ring
  rw [← sub_eq_zero, fac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For `C` neurons, a finite set of history coordinates and order `r`, the restricted
coordinates are exactly the intercepts of nonempty marks of cardinality `r`. In particular
no history coefficients are restricted by this test; its intended order is `r ≥ 2`.
Hypotheses:
* The population size and the requested order are natural numbers.

Sources: Mukherjee and Babadi (2024), Eqs. (6)–(8); S1 Appendix Eq. (14). -/
def restrictedBaselines (C : ℕ) (H : Type*) (r : ℕ) : Finset (Mark C × Option H) := by
  classical
  exact (univ.filter fun m : Mark C => m.val.card = r).map ⟨fun m => (m, none),
    fun _ _ h => congrArg Prod.fst h⟩

/-- For `C` neurons and order `r`, the number of restricted coordinates is the number
of distinct nonempty patterns of that order, independently of the finite history dimension.
Hypotheses:
* `C` and `r` are arbitrary natural numbers; `H` is any history coordinate type.

Sources: Mukherjee and Babadi (2024), S1 Appendix Theorem 2, definition of `M⁽ʳ⁾`. -/
theorem card_restrictedBaselines (C : ℕ) (H : Type*) (r : ℕ) :
    (restrictedBaselines C H r).card = (univ.filter fun m : Mark C => m.val.card = r).card := by
  classical
  simp [restrictedBaselines]

/-- The marginal probability that neuron `c` spikes in a bin with real logits for all
nonempty ensemble patterns is the sum of the probabilities of the marks containing `c`.
Hypotheses:
* All nonempty subsets of a finite population are marks, with finite real logits.

Sources: Mukherjee and Babadi (2024), S1 Appendix §A.1 following Eq. (1). -/
def neuronMass {C : ℕ} (u : Mark C → ℝ) (c : Fin C) : ℝ :=
  ∑ m : Mark C with c ∈ m.val, binMass u (some m)

/-- For finite real logits on all nonempty firing patterns and any neuron `c`, the marginal
spike probability is strictly between zero and one: the singleton mark and silence each
have positive probability. Thus the independent-null log-odds are defined at these marginals.
Hypotheses:
* All nonempty subsets of a finite population are marks, with finite real logits.
* `c` is a member of the population.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eqs. (3), (15)–(16); derived here. -/
theorem neuronMass_mem_Ioo {C : ℕ} (u : Mark C → ℝ) (c : Fin C) :
    neuronMass u c ∈ Set.Ioo 0 1 := by
  classical
  let m : Mark C := ⟨{c}, by simp⟩
  have hm : m ∈ univ.filter (fun a : Mark C => c ∈ a.val) := by simp [m]
  have h := binMass_normalized u
  constructor
  · exact (h.1 (some m)).trans_le (Finset.single_le_sum (fun a _ => (h.1 (some a)).le) hm)
  · have hle : neuronMass u c ≤ ∑ a, binMass u (some a) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => (h.1 (some a)).le)
    linarith [h.1 none, h.2]

/-- For `W+1` bins, fitted coefficients `θ` and observed history vectors
`x`, subtract from the fitted intercept the window mean of the fitted logit minus its
independent-spiking logit. The latter sums the marginal log-odds over the neurons in `m`;
each marginal is obtained by summing the fitted masses of the marks containing that neuron.
This is the unsmoothed constraint; the optional smoother is not part of this definition.
Hypotheses:
* All nonempty firing patterns are included and the history coordinates are finite.
* The window length is positive, represented by `W + 1`.

Sources: Mukherjee and Babadi (2024), Eqs. (7)–(8); S1 Appendix Eqs. (13)–(17). -/
def nullBaseline {C W : ℕ} (x : Fin (W + 1) → H → ℝ)
    (θ : Mark C × Option H → ℝ) (m : Mark C) : ℝ :=
  θ (m, none) - (∑ t : Fin (W + 1), let u := markLogit θ (x t)
    let p := neuronMass u
    u m - ∑ c ∈ m.val, Real.log (p c / (1 - p c))) / ((W : ℝ) + 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extend the free coordinates outside a finite set `s` by the specified fixed values `b`
on `s`. Free parameters need not be zero, and the fixed values need not be zero.
Hypotheses:
* The restricted coordinates form a finite set with decidable membership.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eq. (34), coordinate realization. -/
def restrictedFit (s : Finset ι) (b : ι → ℝ) (η : {i : ι // i ∉ s} → ℝ) (i : ι) : ℝ :=
  if hi : i ∈ s then b i else η ⟨i, hi⟩

/-- For `0 ≤ β < 1`, a common adaptive log-likelihood `ℓ`, a full fit `θ`, and a reduced fit
`η` in the free coordinates outside `s`, set `L = ℓ ∘ restrictedFit s b`. The statistic is
`(1+β)/(1-β) · [2(ℓ(θ)-L(η)) - (B_full-B_reduced)]`. Each bias uses the derivatives of
its own objective. The formula does not assume that sparse fits are unrestricted maxima.
Hypotheses:
* The real coordinate array is finite and the fixed coordinate set has decidable membership.
* The forgetting factor satisfies `0 ≤ β < 1`.

Sources: Mukherjee and Babadi (2024), Eq. (9); S1 Appendix §B.1 and Corollary 2.2. -/
def debiasedDeviance (β : Set.Ico (0 : ℝ) 1) (ℓ : (ι → ℝ) → ℝ) (s : Finset ι)
    (b θ : ι → ℝ) (η : {i : ι // i ∉ s} → ℝ) : ℝ :=
  let L := ℓ ∘ restrictedFit s b
  (1 + β.val) / (1 - β.val) * (2 * (ℓ θ - L η) - (fitBias ℓ θ - fitBias L η))

/-- If `0 ≤ β < 1`, the full fit globally maximizes the common log-likelihood and the
reduced fit locally maximizes its restriction outside the fixed coordinates, the de-biased
deviance is the ordinary rescaled nested likelihood difference, which is nonnegative.
Hypotheses:
* The coordinate set is finite with decidable equality.
* The forgetting factor satisfies `0 ≤ β < 1`.
* The full fit globally maximizes the objective.
* The reduced fit locally maximizes its restriction in the free coordinates.

Sources: Mukherjee and Babadi (2024), S1 Appendix §E.2; nonnegativity derived here. -/
theorem debiasedDeviance_of_maxima (β : Set.Ico (0 : ℝ) 1) (ℓ : (ι → ℝ) → ℝ) (s : Finset ι)
    (b θ : ι → ℝ) (η : {i : ι // i ∉ s} → ℝ) (hF : ∀ v, ℓ v ≤ ℓ θ)
    (hR : IsLocalMax (ℓ ∘ restrictedFit s b) η) :
    debiasedDeviance β ℓ s b θ η =
        (1 + β.val) / (1 - β.val) * (2 * (ℓ θ - ℓ (restrictedFit s b η))) ∧
      0 ≤ debiasedDeviance β ℓ s b θ η := by
  have hloc : IsLocalMax ℓ θ := Filter.Eventually.of_forall hF
  have he : debiasedDeviance β ℓ s b θ η =
      (1 + β.val) / (1 - β.val) * (2 * (ℓ θ - ℓ (restrictedFit s b η))) := by
    simp only [debiasedDeviance, fitBias_eq_zero_of_isLocalMax hloc,
      fitBias_eq_zero_of_isLocalMax hR, sub_self, sub_zero, Function.comp_apply]
  refine ⟨he, ?_⟩
  rw [he]
  exact mul_nonneg (div_nonneg (by linarith [β.property.1]) (sub_pos.mpr β.property.2).le)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (hF _)))

/-- Given `C` neurons, positive window count and width (encoded by successors), real history
covariates, marked data, `0 ≤ β < 1`, and full and free reduced fit coefficients, the
order-`r` statistic applies Eq. (9) to the common weighted marked-bin log-likelihood. Fix
only the order-`r` intercepts, to the full intercept minus its estimated mean excess logit
in the last window. This uses the unsmoothed Eq. (8) and takes the fits as inputs.
Hypotheses:
* The ensemble includes every nonempty mark and finitely many history coordinates.
* Both the number of windows and their common length are positive.
* The forgetting factor satisfies `0 ≤ β < 1`.

Sources: Mukherjee and Babadi (2024), Eqs. (1), (3), (6)–(9); S1 Appendix §A.3. -/
def coordinationDeviance {C k W : ℕ} [DecidableEq H] (r : ℕ) (β : Set.Ico (0 : ℝ) 1)
    (y : Fin (k + 1) → Fin (W + 1) → Option (Mark C))
    (x : Fin (k + 1) → Fin (W + 1) → H → ℝ) (θ : Mark C × Option H → ℝ)
    (η : {i : Mark C × Option H // i ∉ restrictedBaselines C H r} → ℝ) : ℝ :=
  debiasedDeviance β (adaptiveLogLikelihood β y x) (restrictedBaselines C H r)
    (fun i => nullBaseline (x (Fin.last k)) θ i.1) θ η

/-- For finite coordinates, `s` fixed to `b`, a real log-likelihood `ℓ`, a fitted `θ`, and
matrix `A` on the restricted coordinates, subtract the inverse-Hessian score step from `θ`,
extract its deviation from `b` on `s`, and multiply by `A / sqrt((1-β)/(1+β))` for `0 ≤ β < 1`.
In the Gaussian limit calculation `A` whitens the restricted coordinates (its Gram matrix
is the efficient information); the expression itself allows any `A`.
Hypotheses:
* The parameter coordinates and their tested subset are finite.
* The forgetting factor satisfies `0 ≤ β < 1`.

Sources: Mukherjee and Babadi (2024), S1 Appendix Eqs. (32), (66)–(68). -/
def scaledContrast (β : Set.Ico (0 : ℝ) 1) (ℓ : (ι → ℝ) → ℝ) (s : Finset ι)
    (b θ : ι → ℝ) (A : Matrix s s ℝ) (j : s) : ℝ :=
  (A.mulVec (fun i : s => θ i - newtonCorrection ℓ θ i - b i)) j /
    Real.sqrt ((1 - β.val) / (1 + β.val))

/-- For finitely many restricted coordinates and a real shift vector `δ` in whitened
coordinates, the noncentral chi-square law is the distribution of `∑ (Zᵢ+δᵢ)²` for
independent standard normal `Zᵢ`. Its degrees of freedom are the number of coordinates
and its noncentrality is `∑ δᵢ²`. An empty sum has point mass at zero.
Hypotheses:
* There are finitely many coordinates and the shift vector is real.

Sources: Mukherjee and Babadi (2024), S1 Appendix §F.3, Eqs. (66)–(68). -/
def contrastLaw {J : Type*} [Fintype J] (δ : J → ℝ) : Measure ℝ :=
  (Measure.pi fun _ : J => gaussianReal 0 1).map fun z => ∑ j, (z j + δ j) ^ 2

private theorem contrastLaw_eq_euclidean {J : Type*} [Fintype J] (δ : J → ℝ) :
    contrastLaw δ = (stdGaussian (EuclideanSpace ℝ J)).map
      (fun z => ‖z + WithLp.toLp 2 δ‖ ^ 2) := by
  rw [contrastLaw, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  exact (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (z + δ))).symm

/-- **The noncentrality determines the shifted chi-square law.** Two squared-norm statistics
of independent unit-variance Gaussian coordinates have the same law if they have the same
number of coordinates and their mean vectors have the same squared Euclidean length.
This includes zero shifts and the empty coordinate system.
Hypotheses:
* Both coordinate sets are finite and have equal cardinality.
* The sums of squared coordinates of the two real shift vectors are equal.

Sources: Mukherjee and Babadi (2024), S1 Appendix §F.3, Eq. (68); invariance derived here. -/
theorem contrastLaw_eq_of_sum_sq_eq {J K : Type*} [Fintype J] [Fintype K]
    (μ : J → ℝ) (ν : K → ℝ) (hd : Fintype.card J = Fintype.card K)
    (hs : ∑ j, μ j ^ 2 = ∑ j, ν j ^ 2) : contrastLaw μ = contrastLaw ν := by
  let u : EuclideanSpace ℝ J := WithLp.toLp 2 μ
  let v : EuclideanSpace ℝ K := WithLp.toLp 2 ν
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivOfCardEq hd)
  have he : ‖e u‖ = ‖v‖ := by
    rw [e.norm_map]
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by simpa only [EuclideanSpace.real_norm_sq_eq] using hs
    nlinarith [norm_nonneg u, norm_nonneg v]
  let T := e.trans (ℝ ∙ (e u - v))ᗮ.reflection
  have hT : T u = v := Submodule.reflection_sub he
  rw [contrastLaw_eq_euclidean, contrastLaw_eq_euclidean]
  change (stdGaussian _).map (fun z => ‖z + u‖ ^ 2) = (stdGaussian _).map (fun z => ‖z + v‖ ^ 2)
  calc _ = (stdGaussian (EuclideanSpace ℝ J)).map ((fun z => ‖z + v‖ ^ 2) ∘ T) := by
            congr 1
            funext z
            simp only [Function.comp_apply, ← hT, ← T.map_add, T.norm_map]
       _ = ((stdGaussian (EuclideanSpace ℝ J)).map T).map (fun z => ‖z + v‖ ^ 2) :=
            (Measure.map_map (by fun_prop) T.continuous.measurable).symm
       _ = _ := by rw [stdGaussian_map T]

/-- With at least one restricted coordinate and zero local shift, the whitened contrast
law is the central chi-square law with one degree of freedom per restricted coordinate.
Hypotheses:
* The set of restricted coordinates is finite and nonempty.
* The shift is zero.

Sources: Mukherjee and Babadi (2024), S1 Appendix Theorem 2(i), Gaussian calculation. -/
theorem contrastLaw_zero (J : Type*) [Fintype J] [Nonempty J] :
    contrastLaw (0 : J → ℝ) = chiSquareMeasure (Fintype.card J) := by
  simpa [contrastLaw] using (pi_gaussianReal_map_sum_sq (ι := J) Finset.univ_nonempty)

/-- For any finite nonempty set of tested coordinates, a local shift `δ` in whitened units
and level `0 < α < 1`, the power minus the size is `1-α` minus the alternative CDF at the
central upper critical value. This is the unthresholded, unsigned Youden statistic; it
uses an estimated shift when used as a plug-in statistic.
Hypotheses:
* The algebraic expression is defined for any finite index type, real shift, and real `α`.
* Calibration as a test uses positive degrees of freedom and `0 < α < 1`.

Sources: Mukherjee and Babadi (2024), Eq. (10). -/
def youden {J : Type*} [Fintype J] (δ : J → ℝ) (α : ℝ) : ℝ :=
  1 - α - cdf (contrastLaw δ) (chiSquareCriticalValue (Fintype.card J) α)

/-- For `d+1` restricted coordinates, an estimated noncentrality `ν ≥ 0`, and significance
level `0 < α < 1`, the plug-in Youden statistic is `1-α` minus the CDF of the noncentral
chi-square law at the central upper critical value. The mean vector is chosen on the first
coordinate axis, with squared length `ν`.
Hypotheses:
* The number of degrees of freedom is positive (`d + 1`).
* The estimated noncentrality is nonnegative.
* The significance level satisfies `0 < α < 1`.

Sources: Mukherjee and Babadi (2024), Eq. (10). -/
def plugInYouden (d : ℕ) (ν : ℝ≥0) (α : Set.Ioo (0 : ℝ) 1) : ℝ :=
  youden (Pi.single (0 : Fin (d + 1)) (Real.sqrt ν)) α.val

/-- Scalar plug-in calibration agrees with direct calibration using the whole local shift:
the CDF in the Youden statistic is the CDF of the very law of the shifted Gaussian
squared norm, irrespective of which direction realizes the estimated noncentrality.
Hypotheses:
* The finite shift vector has `d+1` coordinates.
* Its squared Euclidean length equals the nonnegative estimated noncentrality `ν`.
* The significance level satisfies `0 < α < 1`.

Sources: Mukherjee and Babadi (2024), Eq. (10), S1 Appendix Eq. (68); derived here. -/
theorem plugInYouden_eq_of_sum_sq {J : Type*} [Fintype J] (δ : J → ℝ) (d : ℕ)
    (ν : ℝ≥0) (α : Set.Ioo (0 : ℝ) 1) (hd : Fintype.card J = d + 1)
    (hν : ∑ j, δ j ^ 2 = ν.val) :
    plugInYouden d ν α = 1 - α.val - cdf (contrastLaw δ) (chiSquareCriticalValue (d + 1) α) := by
  let v : Fin (d + 1) → ℝ := Pi.single 0 (Real.sqrt ν)
  have hv : ∑ j, v j ^ 2 = ν.val := by
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · simp [v, Real.sq_sqrt ν.property]
    · intro j _ hj
      simp [v, Pi.single_eq_of_ne hj]
    · simp
  have hlaw := contrastLaw_eq_of_sum_sq_eq v δ (by simpa using hd.symm) (hv.trans hν.symm)
  change 1 - α.val - cdf (contrastLaw v) _ = _
  rw [hlaw, Fintype.card_fin]

/-- For nonempty finite restricted coordinates and significance level strictly between
zero and one, the unthresholded Youden statistic at zero local shift is zero.
Hypotheses:
* The set of restricted coordinates is finite and nonempty.
* The significance level satisfies `0 < α < 1` and the shift is zero.

Sources: Mukherjee and Babadi (2024), Eq. (10), central case derived here. -/
theorem youden_zero (J : Type*) [Fintype J] [Nonempty J] {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    youden (0 : J → ℝ) α = 0 := by
  have hd : 0 < Fintype.card J := Fintype.card_pos
  let := isProbabilityMeasure_chiSquareMeasure hd
  rw [youden, contrastLaw_zero, chiSquareCriticalValue,
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_chiSquareMeasure hd)
      (show 1 - α ∈ Set.Ioo (0 : ℝ) 1 from ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩), sub_self]

/-- **Distributional step for the adaptive de-biased deviance.** On a probability space,
consider a family of full and restricted fits of real log-likelihoods, with finitely many
coordinates, fixed index set `s`, possibly data-dependent restricted values `b`, and
`0 ≤ βₙ < 1` (in the paper `βₙ ↑ 1`). In whitened coordinates `A`, let `Qₙ` be the
restricted contrast of the one-step fit divided by `sqrt((1-βₙ)/(1+βₙ))`. Suppose `Qₙ-δ`
converges jointly in law to independent standard normals, the Eq. (67) remainder
`Dₙ-∑ⱼ Qₙⱼ²` tends to zero in probability, and each `Dₙ` is a.e. measurable. Then `Dₙ`
converges to a variable with the shifted chi-square law on `|s|` coordinates, of
noncentrality `∑ⱼ δⱼ²`. A zero shift gives the central law for nonempty `s`.
The input CLT and quadratic expansion are hypotheses here, not conclusions about AdOMP.
Hypotheses:
* The indexing filter is countably generated.
* The observations are on a probability space, with finitely many real parameter coordinates.
* The tested index set and matrix are fixed; the fixed coordinate values may be random.
* Every forgetting factor belongs to `[0,1)`.
* The centered scaled contrast converges jointly in law to independent standard normals.
* The difference between the deviance and the squared contrast tends to zero in probability.
* Each deviance in the sequence is almost everywhere measurable.

Sources: Mukherjee and Babadi (2024), S1 Appendix §F.3, Eqs. (65)–(68), and Corollary 2.2. -/
theorem debiasedDeviance_limit_of_quadratic_expansion {N Ω : Type*}
    (l : Filter N) [l.IsCountablyGenerated] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset ι) (β : N → Set.Ico (0 : ℝ) 1)
    (ℓ : N → Ω → (ι → ℝ) → ℝ) (b θ : N → Ω → ι → ℝ)
    (η : N → Ω → {i : ι // i ∉ s} → ℝ) (A : Matrix s s ℝ) (δ : s → ℝ) :
    let Q := fun n a => scaledContrast (β n) (ℓ n a) s (b n a) (θ n a) A
    let D := fun n a => debiasedDeviance (β n) (ℓ n a) s (b n a) (θ n a) (η n a)
    let G := Measure.pi fun _ : s => gaussianReal 0 1
    TendstoInDistribution (fun n a j => Q n a j - δ j) l id (fun _ => P) G →
    TendstoInMeasure P (fun n a => D n a - ∑ j, Q n a j ^ 2) l 0 →
    (∀ n, AEMeasurable (D n) P) →
    TendstoInDistribution D l (fun z => ∑ j, (z j + δ j) ^ 2) (fun _ => P) G ∧
      HasLaw (fun z => ∑ j, (z j + δ j) ^ 2) (contrastLaw δ) G := by
  intro Q D G hCLT hrem hD
  let f : (s → ℝ) → ℝ := fun z => ∑ j, (z j + δ j) ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have hsq : TendstoInDistribution (fun n a => ∑ j, Q n a j ^ 2) l f (fun _ => P) G := by
    apply (hCLT.continuous_comp (g := f) hf).congr _ (Filter.EventuallyEq.rfl)
    intro n
    exact ae_of_all _ fun a => by simp [Function.comp_apply, f]
  exact ⟨tendstoInDistribution_of_tendstoInMeasure_sub D f hsq hrem hD,
    ⟨hf.measurable.aemeasurable, rfl⟩⟩

local notation "Factor" => Set.Ico (0 : ℝ) 1

/-- **Conditional calibration of the fitted marked-bin test as the forgetting factor tends
to one from below.** Use the marked likelihood and its actual estimated order-`r` intercept
restriction in every experiment. If the centered one-step contrast has the standard normal
limit and the quadratic remainder vanishes, the fitted statistic converges to the shifted
sum of squares. Its law is exactly the one whose CDF gives the scalar plug-in Youden statistic.
This is the final implication, not a derivation of those two inputs for greedy fits.
Hypotheses:
* The data live on a probability space, with finitely many neurons and history coordinates.
* Window counts are positive and may depend on `β`; the common bin count per window is positive.
* `β` approaches one through `[0,1)`; the fixed tested set has positive size `d+1`.
* The squared length of the limiting whitened shift equals `ν ≥ 0`; the level is in `(0,1)`.
* The centered, scaled contrast converges jointly in law to independent standard normals.
* The difference of the coordination deviance and its squared contrast tends to zero in probability.
* The coordination deviance is almost everywhere measurable for every forgetting factor.

Sources: Mukherjee and Babadi (2024), Eqs. (8)–(10), S1 Appendix §F.3, Eqs. (65)–(68). -/
theorem coordinationDeviance_limit_and_youden {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [DecidableEq H] {C W : ℕ} (r d : ℕ) (k : Factor → ℕ)
    (y : (β : Factor) → Ω → Fin (k β + 1) → Fin (W + 1) → Option (Mark C))
    (x : (β : Factor) → Ω → Fin (k β + 1) → Fin (W + 1) → H → ℝ)
    (θ : Factor → Ω → Mark C × Option H → ℝ)
    (η : Factor → Ω → {i : Mark C × Option H // i ∉ restrictedBaselines C H r} → ℝ)
    (A : Matrix (restrictedBaselines C H r) (restrictedBaselines C H r) ℝ)
    (δ : restrictedBaselines C H r → ℝ) (ν : ℝ≥0) (α : Set.Ioo (0 : ℝ) 1)
    (hd : (restrictedBaselines C H r).card = d + 1) (hν : ∑ j, δ j ^ 2 = ν.val) :
    let l := Filter.comap (Subtype.val : Factor → ℝ) (nhdsWithin 1 (Set.Iio 1))
    let s := restrictedBaselines C H r
    let L := fun β a => adaptiveLogLikelihood β (y β a) (x β a)
    let b := fun β a (i : Mark C × Option H) => nullBaseline (x β a (Fin.last (k β))) (θ β a) i.1
    let Q := fun β a => scaledContrast β (L β a) s (b β a) (θ β a) A
    let D := fun β a => coordinationDeviance r β (y β a) (x β a) (θ β a) (η β a)
    let G := Measure.pi fun _ : s => gaussianReal 0 1
    let Z := fun z : s → ℝ => ∑ j, (z j + δ j) ^ 2
    TendstoInDistribution (fun β a j => Q β a j - δ j) l id (fun _ => P) G →
    TendstoInMeasure P (fun β a => D β a - ∑ j, Q β a j ^ 2) l 0 →
    (∀ β, AEMeasurable (D β) P) →
    TendstoInDistribution D l Z (fun _ => P) G ∧ HasLaw Z (contrastLaw δ) G ∧
      plugInYouden d ν α = 1 - α.val - cdf (G.map Z) (chiSquareCriticalValue (d + 1) α) := by
  intro l s L b Q D G Z hCLT hrem hD
  obtain ⟨hlim, hlaw⟩ := debiasedDeviance_limit_of_quadratic_expansion l P s id L b θ η A δ
    hCLT hrem hD
  refine ⟨hlim, hlaw, ?_⟩
  rw [show G.map Z = contrastLaw δ from hlaw.map_eq]
  exact plugInYouden_eq_of_sum_sq δ d ν α (by simpa using hd) hν

end MarkedSpiking
