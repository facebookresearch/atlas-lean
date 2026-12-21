/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HierarchicalCountPooled
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaMoments

/-!
# Reproduction number estimation with imported cases and serial-interval uncertainty

Time is discrete. On each day `t` the incidence splits into local cases `Iˡ_t` and imported cases
`Iⁱ_t`, both observed. For a discretized serial-interval distribution `w`, the total
infectiousness of day `t` is `Λ_t(w) = ∑_{s=1}^{t} (Iˡ_{t-s} + Iⁱ_{t-s}) w_s`: imported cases
infect, but they are never counted as offspring. Over the window `W_t = {t - τ, …, t}` the
reproduction number `R_t` is constant, each local count `Iˡ_k` of the window is, given the counts
of the earlier days, `Poisson(R_t Λ_k(w))`, so that their likelihood is the product of these
Poisson masses, and the prior is `R_t ∼ Gamma(a, b)` (shape `a`, scale `b`). Given
`w`, the posterior of `R_t` is the gamma law of shape `a + ∑_{k ∈ W_t} Iˡ_k` and scale
`(∑_{k ∈ W_t} Λ_k(w) + 1/b)⁻¹`. Given a sample `w⁽¹⁾, …, w⁽ⁿ⁾` of serial-interval
distributions, Thompson et al. (2019) approximate the posterior of `R_t` given both the incidence
and the transmission pairs by the equal-weight mixture of these gamma laws. A continuous
serial-interval density `g` is discretized as `w_s = ∫_{s-1/2}^{s+1/2} g` for `s ≥ 1`, `w_0 = 0`,
then renormalized to sum to `1`.

## Main definitions

* `totalInfectiousness Iˡ Iⁱ w t`: `Λ_t(w)`, counting local and imported cases.
* `window τ t`: the window `W_t = {t - τ, …, t}`.
* `windowLikelihood Iˡ Iⁱ w τ t R`: the Poisson likelihood of the local counts of `W_t`.
* `posteriorShape a Iˡ τ t` and `posteriorScale b Iˡ Iⁱ w τ t`: the shape and scale of the
  posterior.
* `posteriorMixture a b Iˡ Iⁱ τ t ws`: the equal-weight mixture of the gamma posteriors for the
  serial-interval distributions `ws i`.
* `serialIntervalMass g s` and `discretizedSerialInterval g s`: the discretization of a continuous
  serial-interval density `g`, before and after renormalization.

## Main results

* `posterior_eq_gammaPDFReal`: the conjugate gamma posterior of `R_t` and its mean.
* `posteriorMixture_eq_withDensity`: the mixture is a probability law whose density is the average
  of the posterior densities given each `ws i`.
* `hasSum_discretizedSerialInterval`: the masses `w_s` sum to `∫_{1/2}^∞ g`, and the renormalized
  weights form a serial-interval distribution: `w_0 = 0`, `w_s ≥ 0` and `∑ w_s = 1`.

## Implementation notes

The posterior is stated, as in the module `Domains.Biology.Omics.HierarchicalCountPooled`, as the
density identity "likelihood times prior density over the marginal likelihood". On the window days
of positive infectiousness it is
`MathlibExt.Biology.Omics.HierarchicalCountPooled.pooledPosterior_eq_gammaPDFReal` with exposures
`Λ_k(w)`; a window day with `Λ_k(w) = 0` and `Iˡ_k > 0` makes the likelihood vanish
for every `R`, so the posterior needs every window day with `Λ_k(w) = 0` to have no local case.
The window is cut at day `0` when `τ > t`. The posterior holds for all nonnegative weights `w`,
which need not sum to `1`. Days start at `0` and `Λ_t(w)` reads the counts of day `0`, as in the
source; `Domains.Biology.Epidemiology.RenewalEliminationProbability.totalInfectiousness`, whose
curves start on day `1` and have no imported cases, is not reused for this reason.

## References

* R. N. Thompson, J. E. Stockwin, R. D. van Gaalen, J. A. Polonsky, Z. N. Kamvar, P. A. Demarsh,
  E. Dahlqwist, S. Li, E. Miguel, T. Jombart, J. Lessler, S. Cauchemez, A. Cori, *Improved
  inference of time-varying reproduction numbers during infectious disease outbreaks*, Epidemics
  29 (2019), 100356, Sections 2.1–2.2, <https://doi.org/10.1016/j.epidem.2019.100356>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open MathlibExt.Biology.Omics.HierarchicalCount MathlibExt.Biology.Omics.HierarchicalCountPooled

namespace Domains.Biology.Epidemiology.ImportedCasesReproductionNumber

/-- **Total infectiousness with imported cases.** For local and imported incidence curves `Iˡ`
and `Iⁱ` and serial-interval weights `w`, the total infectiousness of day `t` is
`Λ_t(w) = ∑_{s=1}^{t} (Iˡ_{t-s} + Iⁱ_{t-s}) w_s`, a sum over the counts of the days
`0, …, t - 1` (an empty sum, `0`, for `t = 0`). Imported cases contribute to it as infectors.

Source: Thompson et al. (2019), Section 2.2. -/
noncomputable def totalInfectiousness (Iloc Iimp : ℕ → ℕ) (w : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 t, ((Iloc (t - s) + Iimp (t - s) : ℕ) : ℝ) * w s

/-- The estimation window `W_t = {t - τ, …, t}` of day `t`, cut at day `0` when `τ > t`.

Source: Thompson et al. (2019), Section 2.2; the cut at day `0` is original to this formalization.
-/
def window (τ t : ℕ) : Finset ℕ :=
  Icc (t - τ) t

/-- **Likelihood of the local counts of a window.** For a reproduction number `R`, the likelihood
`∏_{k ∈ W_t} e^{-R Λ_k(w)} (R Λ_k(w))^{Iˡ_k} / Iˡ_k!` of the local counts of the window `W_t`
when each local count `Iˡ_k`, given the counts of the earlier days, is `Poisson(R Λ_k(w))`;
imported counts enter only through `Λ_k(w)`. Each factor is the Poisson mass
`poissonExposureLik (Λ_k(w)) (Iˡ_k) R`.

Source: Thompson et al. (2019), Section 2.2. -/
noncomputable def windowLikelihood (Iloc Iimp : ℕ → ℕ) (w : ℕ → ℝ) (τ t : ℕ) (R : ℝ) : ℝ :=
  ∏ k ∈ window τ t, poissonExposureLik (totalInfectiousness Iloc Iimp w k) (Iloc k) R

/-- The posterior shape `a + ∑_{k ∈ W_t} Iˡ_k` for the gamma prior of shape `a`.

Source: Thompson et al. (2019), Section 2.2. -/
noncomputable def posteriorShape (a : ℝ) (Iloc : ℕ → ℕ) (τ t : ℕ) : ℝ :=
  a + ∑ k ∈ window τ t, (Iloc k : ℝ)

/-- The posterior scale `(∑_{k ∈ W_t} Λ_k(w) + 1/b)⁻¹` for the gamma prior of scale `b`.

Source: Thompson et al. (2019), Section 2.2. -/
noncomputable def posteriorScale (b : ℝ) (Iloc Iimp : ℕ → ℕ) (w : ℕ → ℝ) (τ t : ℕ) : ℝ :=
  (∑ k ∈ window τ t, totalInfectiousness Iloc Iimp w k + 1 / b)⁻¹

theorem totalInfectiousness_nonneg {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s) (Iloc Iimp : ℕ → ℕ) (t : ℕ) :
    0 ≤ totalInfectiousness Iloc Iimp w t :=
  sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hw s)

/-- **Conjugate posterior of the reproduction number with imported cases.** Let the prior of
`R_t` be the gamma law of shape `a > 0` and scale `b > 0` (rate `1/b`), let `w_s ≥ 0` be
serial-interval weights (a serial-interval distribution, with `w_0 = 0` and `∑_s w_s = 1`, is one
case), and let each local count `Iˡ_k` of the window `W_t = {t - τ, …, t}`, given the counts of
the earlier days, be `Poisson(R_t Λ_k(w))`, where `Λ_k(w)` counts local and imported cases.
Suppose every window day with `Λ_k(w) = 0` has `Iˡ_k = 0` (otherwise the local counts have
likelihood `0` for every `R`). Then the marginal likelihood `∫ L dGamma(a, b)` of the local counts
is positive, the posterior density of `R_t` (likelihood times prior density over the marginal
likelihood) is the density of the gamma law of shape `a + ∑_{k ∈ W_t} Iˡ_k` and scale
`(∑_{k ∈ W_t} Λ_k(w) + 1/b)⁻¹` at every `R`, and that law has mean
`(a + ∑_{k ∈ W_t} Iˡ_k) / (∑_{k ∈ W_t} Λ_k(w) + 1/b)`.

Source: Thompson et al. (2019), Section 2.2 (the gamma posterior and its shape and scale). The
positivity of the marginal likelihood, the hypothesis on the days with `Λ_k(w) = 0` and the mean
are derived here; allowing weights that need not sum to `1` is original to this formalization. -/
theorem posterior_eq_gammaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {w : ℕ → ℝ}
    (hw : ∀ s, 0 ≤ w s) (Iloc Iimp : ℕ → ℕ) (τ t : ℕ)
    (hpos : ∀ k ∈ window τ t, totalInfectiousness Iloc Iimp w k = 0 → Iloc k = 0) :
    0 < ∫ r, windowLikelihood Iloc Iimp w τ t r ∂gammaMeasure a b⁻¹ ∧
    (∀ R, windowLikelihood Iloc Iimp w τ t R * gammaPDFReal a b⁻¹ R /
        ∫ r, windowLikelihood Iloc Iimp w τ t r ∂gammaMeasure a b⁻¹ =
      gammaPDFReal (posteriorShape a Iloc τ t) (posteriorScale b Iloc Iimp w τ t)⁻¹ R) ∧
    ∫ r, r ∂gammaMeasure (posteriorShape a Iloc τ t) (posteriorScale b Iloc Iimp w τ t)⁻¹ =
      (a + ∑ k ∈ window τ t, (Iloc k : ℝ)) /
        (∑ k ∈ window τ t, totalInfectiousness Iloc Iimp w k + 1 / b) := by
  classical
  set Λ : ℕ → ℝ := totalInfectiousness Iloc Iimp w with hΛdef
  have hΛ0 : ∀ k, 0 ≤ Λ k := totalInfectiousness_nonneg hw Iloc Iimp
  -- The window days of positive infectiousness; the others have no local case, by `hpos`.
  set T : Finset ℕ := (window τ t).filter (fun k => 0 < Λ k) with hTdef
  have hTsub : T ⊆ window τ t := filter_subset _ _
  have hmem : ∀ k ∈ T, 0 < Λ k := fun k hk => (mem_filter.1 hk).2
  have hzero : ∀ k ∈ window τ t, k ∉ T → Λ k = 0 ∧ Iloc k = 0 := by
    intro k hk hkT
    have hΛk : Λ k = 0 :=
      le_antisymm (not_lt.1 fun h => hkT (mem_filter.2 ⟨hk, h⟩)) (hΛ0 k)
    exact ⟨hΛk, hpos k hk hΛk⟩
  have hlik : ∀ r, windowLikelihood Iloc Iimp w τ t r =
      pooledLik (fun k : T => Λ k) (fun k : T => Iloc k) r := by
    intro r
    rw [windowLikelihood, ← hΛdef, pooledLik,
      prod_coe_sort T (fun k => poissonExposureLik (Λ k) (Iloc k) r)]
    refine (prod_subset hTsub fun k hk hkT => ?_).symm
    obtain ⟨hΛk, hIk⟩ := hzero k hk hkT
    simp [poissonExposureLik, hΛk, hIk]
  have hmarg : ∫ r, windowLikelihood Iloc Iimp w τ t r ∂gammaMeasure a b⁻¹ =
      pooledMarginalLik a b⁻¹ (fun k : T => Λ k) (fun k : T => Iloc k) := by
    rw [pooledMarginalLik]
    exact integral_congr_ae (Filter.Eventually.of_forall hlik)
  have hshape : posteriorShape a Iloc τ t = a + ((∑ k : T, Iloc k : ℕ) : ℝ) := by
    rw [posteriorShape, Nat.cast_sum, sum_coe_sort T (fun k => ((Iloc k : ℕ) : ℝ))]
    congr 1
    exact (sum_subset hTsub fun k hk hkT => by simp [(hzero k hk hkT).2]).symm
  have hrate : (posteriorScale b Iloc Iimp w τ t)⁻¹ = b⁻¹ + ∑ k : T, Λ k := by
    rw [posteriorScale, inv_inv, sum_coe_sort T Λ, one_div, add_comm]
    congr 1
    exact (sum_subset hTsub fun k hk hkT => (hzero k hk hkT).1).symm
  have hdens : ∀ R, windowLikelihood Iloc Iimp w τ t R * gammaPDFReal a b⁻¹ R /
      ∫ r, windowLikelihood Iloc Iimp w τ t r ∂gammaMeasure a b⁻¹ =
      gammaPDFReal (posteriorShape a Iloc τ t) (posteriorScale b Iloc Iimp w τ t)⁻¹ R := by
    intro R
    rw [hlik R, hmarg, pooledPosterior_eq_gammaPDFReal ha (inv_pos.2 hb)
      (fun k : T => hmem k k.2), hshape, hrate]
  have hshape_pos : 0 < posteriorShape a Iloc τ t :=
    add_pos_of_pos_of_nonneg ha (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hrate_pos : 0 < (posteriorScale b Iloc Iimp w τ t)⁻¹ := by
    rw [hrate]
    exact add_pos_of_pos_of_nonneg (inv_pos.2 hb) (sum_nonneg fun k _ => hΛ0 k)
  refine ⟨?_, hdens, ?_⟩
  · -- At `R = 1` the posterior density is positive, so the marginal likelihood is positive.
    have hL1 : 0 < windowLikelihood Iloc Iimp w τ t 1 := by
      rw [windowLikelihood, ← hΛdef]
      refine prod_pos fun k hk => ?_
      rcases (hΛ0 k).eq_or_lt with h | h
      · have hIk : Iloc k = 0 := hpos k hk h.symm
        rw [poissonExposureLik, hIk, ← h]
        norm_num
      · unfold poissonExposureLik
        positivity
    have hprior : 0 < gammaPDFReal a b⁻¹ 1 := gammaPDFReal_pos ha (inv_pos.2 hb) one_pos
    have hpost := gammaPDFReal_pos hshape_pos hrate_pos one_pos
    rw [← hdens 1] at hpost
    exact (div_pos_iff_of_pos_left (mul_pos hL1 hprior)).1 hpost
  · rw [integral_id_gammaMeasure hshape_pos hrate_pos, posteriorShape, posteriorScale, inv_inv]

/-- **Serial-interval mixture of the posteriors.** For a sample `w⁽¹⁾, …, w⁽ⁿ⁾` of
serial-interval distributions (`ws i`), the equal-weight mixture
`(1/n) ∑_i Gamma(a + ∑_{k ∈ W_t} Iˡ_k, (∑_{k ∈ W_t} Λ_k(w⁽ⁱ⁾) + 1/b)⁻¹)` (shape and scale) of the
gamma posteriors of `R_t` given each `w⁽ⁱ⁾`. It is the zero measure when `n = 0`.

Source: Thompson et al. (2019), Section 2.2, which uses this mixture as an approximation of the
posterior of `R_t` given both the incidence and the transmission pairs, and samples it by drawing
`m` values of `R_t` from each component; neither the approximation nor the sampling is formalized
here. -/
noncomputable def posteriorMixture (a b : ℝ) (Iloc Iimp : ℕ → ℕ) (τ t : ℕ) {n : ℕ}
    (ws : Fin n → ℕ → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, gammaMeasure (posteriorShape a Iloc τ t)
    (posteriorScale b Iloc Iimp (ws i) τ t)⁻¹

/-- **The serial-interval mixture averages the posteriors.** Let the prior of `R_t` be the gamma
law of shape `a > 0` and scale `b > 0`, let `w⁽¹⁾, …, w⁽ⁿ⁾` (`ws i`, with `n ≥ 1`) be nonnegative
serial-interval weights, and suppose that for each `i` every window day with `Λ_k(w⁽ⁱ⁾) = 0` has
`Iˡ_k = 0`. Then the equal-weight mixture of the gamma posteriors is a probability law, and it has
density `R ↦ (1/n) ∑_i L_i(R) π(R) / ∫ L_i dπ` with respect to Lebesgue measure, the average of
the posterior densities of `R_t` given each `w⁽ⁱ⁾`, where `L_i` is the likelihood of the local
counts of the window for `w⁽ⁱ⁾` and `π` is the density of the prior.

Source: Thompson et al. (2019), Section 2.2 (the mixture); the density identity is derived here,
and allowing weights that need not sum to `1` is original to this formalization. -/
theorem posteriorMixture_eq_withDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Iloc Iimp : ℕ → ℕ)
    (τ t : ℕ) {n : ℕ} (hn : 0 < n) (ws : Fin n → ℕ → ℝ) (hws : ∀ i s, 0 ≤ ws i s)
    (hpos : ∀ i, ∀ k ∈ window τ t, totalInfectiousness Iloc Iimp (ws i) k = 0 → Iloc k = 0) :
    IsProbabilityMeasure (posteriorMixture a b Iloc Iimp τ t ws) ∧
    posteriorMixture a b Iloc Iimp τ t ws = volume.withDensity fun R => ENNReal.ofReal
      ((n : ℝ)⁻¹ * ∑ i, windowLikelihood Iloc Iimp (ws i) τ t R * gammaPDFReal a b⁻¹ R /
        ∫ r, windowLikelihood Iloc Iimp (ws i) τ t r ∂gammaMeasure a b⁻¹) := by
  have hpost := fun i => posterior_eq_gammaPDFReal ha hb (hws i) Iloc Iimp τ t (hpos i)
  set α := posteriorShape a Iloc τ t
  set β : Fin n → ℝ := fun i => (posteriorScale b Iloc Iimp (ws i) τ t)⁻¹ with hβdef
  have hα : 0 < α := add_pos_of_pos_of_nonneg ha (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hβ : ∀ i, 0 < β i := fun i => by
    simp only [hβdef, posteriorScale, inv_inv]
    exact add_pos_of_nonneg_of_pos
      (sum_nonneg fun k _ => totalInfectiousness_nonneg (hws i) Iloc Iimp k)
      (one_div_pos.2 hb)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨⟨?_⟩, ?_⟩
  · have := fun i => isProbabilityMeasure_gammaMeasure hα (hβ i)
    simp only [posteriorMixture, smul_apply, FunLike.coe_sum, Finset.sum_apply, measure_univ,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)
  · simp_rw [fun i R => (hpost i).2.1 R]
    ext S hS
    rw [withDensity_apply _ hS, posteriorMixture, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul]
    change (n : ℝ≥0∞)⁻¹ * ∑ i, gammaMeasure α (β i) S = _
    have hfun : (fun R => ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, gammaPDFReal α (β i) R)) =
        fun R => (n : ℝ≥0∞)⁻¹ * ∑ i, gammaPDF α (β i) R := by
      funext R
      rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun i _ => gammaPDFReal_nonneg hα (hβ i) R]
      rfl
    rw [hfun,
      lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => measurable_gammaPDF α (β i)),
      lintegral_finsetSum _ fun i _ => measurable_gammaPDF α (β i)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [gammaMeasure, withDensity_apply _ hS]

/-- The mass `∫_{s-1/2}^{s+1/2} g` that the discretization of a continuous serial-interval
density `g` gives to the delay of `s ≥ 1` days, and `0` to the delay of `0` days, before
renormalization.

Source: Thompson et al. (2019), Section 2.1. -/
noncomputable def serialIntervalMass (g : ℝ → ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0 else ∫ x in (s - 1 / 2 : ℝ)..(s + 1 / 2), g x

/-- **Discretized serial-interval distribution.** The masses `serialIntervalMass g s` of a
continuous serial-interval density `g`, renormalized by their sum to sum to `1`.

Source: Thompson et al. (2019), Section 2.1. -/
noncomputable def discretizedSerialInterval (g : ℝ → ℝ) (s : ℕ) : ℝ :=
  serialIntervalMass g s / ∑' u, serialIntervalMass g u

/-- **The discretized serial interval is a serial-interval distribution.** Let `g ≥ 0` be
integrable on `(1/2, ∞)` with `∫_{1/2}^∞ g > 0` (in Lean the integrability follows from
`0 < ∫_{1/2}^∞ g`, since a function that is not integrable has Bochner integral `0`). Then the
masses `w_s = ∫_{s-1/2}^{s+1/2} g` (`s ≥ 1`), `w_0 = 0`, sum to `∫_{1/2}^∞ g`, and the
renormalized weights satisfy `w_0 = 0`, `w_s ≥ 0` for every `s` and `∑_s w_s = 1`.

Source: Thompson et al. (2019), Section 2.1 (the discretization); that the masses sum to
`∫_{1/2}^∞ g` is derived here. -/
theorem hasSum_discretizedSerialInterval {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hpos : 0 < ∫ x in Set.Ioi (1 / 2), g x) :
    HasSum (serialIntervalMass g) (∫ x in Set.Ioi (1 / 2), g x) ∧
    discretizedSerialInterval g 0 = 0 ∧ (∀ s, 0 ≤ discretizedSerialInterval g s) ∧
    HasSum (discretizedSerialInterval g) 1 := by
  have hint : IntegrableOn g (Set.Ioi (1 / 2)) := Integrable.of_integral_ne_zero hpos.ne'
  set A := ∫ x in Set.Ioi (1 / 2), g x
  -- The unit cells `(n + 1/2, n + 3/2]`, `n ∈ ℕ`, tile `(1/2, ∞)`.
  set c : ℕ → Set ℝ := fun n => Set.Ioc ((n : ℝ) + 1 / 2) (n + 3 / 2) with hcdef
  have hunion : (⋃ n, c n) = Set.Ioi (1 / 2) := by
    ext x
    simp only [hcdef, Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hn, -⟩
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · intro hx
      rcases le_or_gt x (3 / 2) with h | h
      · exact ⟨0, by norm_num; linarith, by norm_num; linarith⟩
      · refine ⟨⌈x - 3 / 2⌉₊, ?_, ?_⟩
        · linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x - 3 / 2)]
        · linarith [Nat.le_ceil (x - 3 / 2)]
  have hdisj : Pairwise (Function.onFun Disjoint c) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun x hxm hxn => hmn ?_
    simp only [hcdef, Set.mem_Ioc] at hxm hxn
    have h1 : (m : ℝ) < n + 1 := by linarith
    have h2 : (n : ℝ) < m + 1 := by linarith
    have h1' : m < n + 1 := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega
  have hcell : HasSum (fun n => ∫ x in c n, g x) A := by
    have h := hasSum_integral_iUnion (fun n => measurableSet_Ioc) hdisj (hunion ▸ hint)
    rwa [hunion] at h
  have hmass : HasSum (serialIntervalMass g) A := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    have h0 : serialIntervalMass g 0 = 0 := by simp [serialIntervalMass]
    rw [range_one, sum_singleton, h0, sub_zero]
    refine hcell.congr_fun fun n => ?_
    have hlo : ((n + 1 : ℕ) : ℝ) - 1 / 2 = n + 1 / 2 := by push_cast; ring
    have hhi : ((n + 1 : ℕ) : ℝ) + 1 / 2 = n + 3 / 2 := by push_cast; ring
    simp only [serialIntervalMass, Nat.succ_ne_zero, ↓reduceIte, hlo, hhi, hcdef]
    rw [intervalIntegral.integral_of_le (by linarith)]
  have hnonneg : ∀ s, 0 ≤ serialIntervalMass g s := by
    intro s
    unfold serialIntervalMass
    split_ifs
    · exact le_rfl
    · exact intervalIntegral.integral_nonneg (by linarith) fun x _ => hg x
  have htsum : ∑' u, serialIntervalMass g u = A := hmass.tsum_eq
  refine ⟨hmass, by simp [discretizedSerialInterval, serialIntervalMass], fun s => ?_, ?_⟩
  · rw [discretizedSerialInterval, htsum]
    exact div_nonneg (hnonneg s) hpos.le
  · have h := hmass.div_const A
    rw [div_self hpos.ne'] at h
    have hfun : discretizedSerialInterval g = fun s => serialIntervalMass g s / A := by
      funext s
      rw [discretizedSerialInterval, htsum]
    rw [hfun]
    exact h

end Domains.Biology.Epidemiology.ImportedCasesReproductionNumber
