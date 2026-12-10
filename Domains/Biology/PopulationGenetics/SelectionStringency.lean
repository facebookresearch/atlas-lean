/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.PopulationGenetics.Coalescent.SFSFuCovariance
import MathlibExt.Probability.Distributions.ExponentialMaximum
import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Two-parent model of selection stringency

Two parents differ in fitness by `Δx ≥ 0`: the fitter has fitness `0`, the other `-Δx`. A budget
of `n` mutants is split into `nlow` mutants of the less-fit parent and `n - nlow` of the fitter
one. Mutant `i` has fitness `Y i - Δx` if it is among the first `nlow`, and `Y i` otherwise, where
the fitness effects `Y i` are independent, exponential of rate `rlow` for the less-fit parent and
`rhigh` for the fitter one. The outcome is the maximum fitness `M` of the `n` mutants
(`maxFitness`).

For `n ≥ 1` mutants:

* `P(M ≤ t) = F_{rlow}(t + Δx)^{nlow} F_{rhigh}(t)^{n - nlow}` for every real `t`, with `F_r` the
  distribution function of the exponential law of rate `r`.
* With a common rate `r`, the fitter parent alone (`nlow = 0`) gives
  `E[M] = (1 + 1/2 + ⋯ + 1/n) / r`. Realizing every split on the same effects `Y i`,
  `M` for `nlow` is at most `M` for `nlow = 0` everywhere, so its distribution function is at
  least as large and its mean at most as large, strictly when `Δx > 0` and `nlow ≥ 1`.

## Main definitions

* `maxFitness`: the maximum fitness of the mutants.
* `effectLaw`: the product measure of independent exponential fitness effects, for given rates.

## Main results

* `maxFitness_law_and_stringency`: the statements above.
* `effectLaw_coords`: under `effectLaw`, the coordinates are independent with the model's laws.

## Implementation notes

The distribution function of a maximum of independent random variables and the expected maximum
of independent exponential random variables are `ProbabilityTheory.iIndepFun.measureReal_iSup_le`
and `ProbabilityTheory.integral_iSup_of_hasLaw_expMeasure`
(`MathlibExt/Probability/Distributions/ExponentialMaximum.lean`). The strict inequality of the
means comes from the event that `Y 0 > 1` and `Y i ≤ 1` for every other `i`, which has positive
probability, and on which the split `nlow ≥ 1` has a strictly smaller maximum.

The source's model: Alpay and Desai take `Δx > 0`, draw the fitnesses of the mutants of the
less-fit parent independently as `Exponential(λlow) - Δx` and those of the fitter parent as
`Exponential(λhigh)`, set `M = max(x₁, …, xₙ)`, and draw `λlow, λhigh` independently from
`Exponential(α)`. This module takes `Δx ≥ 0` and fixed rates; for given positive rates,
`effectLaw` is the law of the fitness effects, and the statements hold for every pair of rates.

The source's version of `maxFitness`: Alpay and Desai define `M` for `Δx > 0`, `nlow ≤ n` and
exponential fitness effects (Results, "Diversification can help explore heterogeneous DFEs", and
Methods, "Two-parent model"); `maxFitness` takes any real `Δx`, any natural `nlow` and any real
functions `Y i`.

## References

* B. A. Alpay and M. M. Desai, *Effects of selection stringency on the outcomes of directed
  evolution*, PLoS ONE 19 (2024) e0311438 (the published version, read on PubMed Central,
  PMC11472920): Results, "Diversification can help explore heterogeneous DFEs", and Methods,
  "Two-parent model".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset

namespace Domains.Biology.PopulationGenetics.SelectionStringency

open MathlibExt.Biology.PopulationGenetics.Coalescent.SFSFuCovariance (harm)

/-- **Maximum fitness of the mutants in the two-parent model.** For a real number $\Delta x$, a
natural number $n_{\mathrm{low}}$ and real functions $Y_0, \dots, Y_{n-1}$ on a set $\Omega$, the
function

$$M(\omega) = \max_{i < n} \big(Y_i(\omega) - \Delta x \cdot [i < n_{\mathrm{low}}]\big),$$

with the maximum over no index read as $0$.

Source: introduced here, generalizing the maximum fitness $M$ of B. A. Alpay and M. M. Desai,
*Effects of selection stringency on the outcomes of directed evolution*, PLoS ONE 19 (2024)
e0311438 (the published version, read on PubMed Central, PMC11472920): Results, "Diversification
can help explore heterogeneous DFEs", and Methods, "Two-parent model". The module notes give the
source's version. -/
noncomputable def maxFitness {Ω : Type*} {n : ℕ} (Δx : ℝ) (nlow : ℕ) (Y : Fin n → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ⨆ i : Fin n, (Y i ω - if (i : ℕ) < nlow then Δx else 0)

/-- **Product measure of the fitness effects in the two-parent model.** For natural numbers $n$
and $n_{\mathrm{low}}$ and real numbers $r_{\mathrm{low}}$ and $r_{\mathrm{high}}$, the product
measure on $\mathbb R^n$ whose $i$-th factor has density $x \mapsto \max(r_i e^{-r_i x}, 0)$ on
$[0, \infty)$ and $0$ elsewhere, with $r_i = r_{\mathrm{low}}$ for $i < n_{\mathrm{low}}$ and
$r_i = r_{\mathrm{high}}$ otherwise.

Source: introduced here. -/
noncomputable def effectLaw (n nlow : ℕ) (rlow rhigh : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => expMeasure (if (i : ℕ) < nlow then rlow else rhigh)

/-- **The coordinates under the product measure of the fitness effects.** For natural numbers $n$
and $n_{\mathrm{low}}$ and real numbers $r_{\mathrm{low}}, r_{\mathrm{high}} > 0$, the product
measure of the fitness effects in the two-parent model is a probability measure under which the
coordinates $\omega_i$ are independent and $\omega_i$ has the exponential law of rate
$r_{\mathrm{low}}$ for $i < n_{\mathrm{low}}$ and of rate $r_{\mathrm{high}}$ otherwise.

Source: derived here: the measure is a product of exponential probability laws. -/
theorem effectLaw_coords (n nlow : ℕ) {rlow rhigh : ℝ} (hlow : 0 < rlow) (hhigh : 0 < rhigh) :
    IsProbabilityMeasure (effectLaw n nlow rlow rhigh) ∧
      iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) => ω i) (effectLaw n nlow rlow rhigh) ∧
      ∀ i : Fin n, HasLaw (fun ω : Fin n → ℝ => ω i)
        (expMeasure (if (i : ℕ) < nlow then rlow else rhigh)) (effectLaw n nlow rlow rhigh) := by
  have h (i : Fin n) : IsProbabilityMeasure
      (expMeasure (if (i : ℕ) < nlow then rlow else rhigh)) := by
    split_ifs
    · exact isProbabilityMeasure_expMeasure hlow
    · exact isProbabilityMeasure_expMeasure hhigh
  exact ⟨by unfold effectLaw; infer_instance,
    iIndepFun_pi (X := fun _ x => x) fun _ => measurable_id.aemeasurable,
    fun i => (measurePreserving_eval
      (fun j : Fin n => expMeasure (if (j : ℕ) < nlow then rlow else rhigh)) i).hasLaw⟩

variable {Ω : Type*} {n : ℕ} {Y : Fin n → Ω → ℝ}

-- The maximum fitness is bounded above by the largest effect, for `Δx ≥ 0`.
private theorem maxFitness_le_maxFitness_zero (hn : 0 < n) {Δx : ℝ} (hΔx : 0 ≤ Δx) (nlow : ℕ)
    (ω : Ω) : maxFitness Δx nlow Y ω ≤ maxFitness Δx 0 Y ω := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ciSup_le fun i => ?_
  have hb : BddAbove (range fun j : Fin n => Y j ω - if (j : ℕ) < 0 then Δx else 0) :=
    (Set.finite_range _).bddAbove
  refine le_trans ?_ (le_ciSup hb i)
  split_ifs <;> simp_all

private theorem measurable_maxFitness [MeasurableSpace Ω] (hY : ∀ i, Measurable (Y i)) (Δx : ℝ)
    (nlow : ℕ) :
    Measurable (maxFitness Δx nlow Y) :=
  Measurable.iSup fun i => (hY i).sub_const _

-- `|M| ≤ ∑ i, |Y i| + |Δx|`, so `M` is integrable when the effects are.
private theorem integrable_maxFitness [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hn : 0 < n) (hY : ∀ i, Measurable (Y i)) (hint : ∀ i, Integrable (Y i) P) (Δx : ℝ)
    (nlow : ℕ) : Integrable (maxFitness Δx nlow Y) P := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Integrable.mono' ((integrable_finsetSum univ fun i _ => (hint i).abs).add
    (integrable_const |Δx|)) (measurable_maxFitness hY Δx nlow).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have hb : BddAbove (range fun j : Fin n => Y j ω - if (j : ℕ) < nlow then Δx else 0) :=
    (Set.finite_range _).bddAbove
  have hterm (i : Fin n) : |Y i ω - if (i : ℕ) < nlow then Δx else 0| ≤
      ∑ j, |Y j ω| + |Δx| := by
    have h1 : |Y i ω| ≤ ∑ j, |Y j ω| :=
      single_le_sum (f := fun j => |Y j ω|) (fun j _ => abs_nonneg _) (mem_univ i)
    have h2 : |(if (i : ℕ) < nlow then Δx else 0)| ≤ |Δx| := by split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
    (f := fun j : Fin n => Y j ω - if (j : ℕ) < nlow then Δx else 0)
  rw [Real.norm_eq_abs, maxFitness, ← hi]
  exact hterm i

/-- **Law of the maximum fitness, and the best split at equal rates.** Let $n \ge 1$, let
$Y_0, \dots, Y_{n-1}$ be independent real random variables and let $\Delta x \ge 0$. Let
$M_{n_{\mathrm{low}}}$ be the maximum fitness of the $n$ mutants when the first $n_{\mathrm{low}}$
are mutants of the less-fit parent and $Y_i$ is the fitness effect of mutant $i$, and let $F_r$
be the distribution function of the exponential law of rate $r$.

Law: if $n_{\mathrm{low}} \le n$ and $Y_i$ has the exponential law of rate
$r_{\mathrm{low}} > 0$ for $i < n_{\mathrm{low}}$ and of rate $r_{\mathrm{high}} > 0$ otherwise,
then for every real $t$

$$P(M_{n_{\mathrm{low}}} \le t) = F_{r_{\mathrm{low}}}(t + \Delta x)^{n_{\mathrm{low}}}\,
  F_{r_{\mathrm{high}}}(t)^{n - n_{\mathrm{low}}}.$$

Equal rates: if every $Y_i$ has the exponential law of a common rate $r > 0$, then

$$\mathbb E[M_0] = \frac{H_n}{r}, \qquad H_n = \sum_{i=1}^{n} \frac1i,$$

and for every $n_{\mathrm{low}}$, $M_{n_{\mathrm{low}}} \le M_0$ at every point,
$P(M_0 \le t) \le P(M_{n_{\mathrm{low}}} \le t)$ for every real $t$, and
$\mathbb E[M_{n_{\mathrm{low}}}] \le \mathbb E[M_0]$, with strict inequality when $\Delta x > 0$
and $n_{\mathrm{low}} \ge 1$.

The source's version: Alpay and Desai take $\Delta x > 0$ and $n_{\mathrm{low}} \le n$, state the
expected maximum $\sum_{i=1}^n 1/(\lambda i)$ of $n$ independent exponential random variables
with rate $\lambda$, and state that if $\lambda_{\mathrm{low}} = \lambda_{\mathrm{high}}$, then
$n_{\mathrm{low}} = 0$ clearly maximizes $M$.

Source: B. A. Alpay and M. M. Desai, *Effects of selection stringency on the outcomes of directed
evolution*, PLoS ONE 19 (2024) e0311438 (the published version, read on PubMed Central,
PMC11472920): Results, "Diversification can help explore heterogeneous DFEs", and Methods,
"Two-parent model". The law of $M_{n_{\mathrm{low}}}$, the comparison
$M_{n_{\mathrm{low}}} \le M_0$ under shared fitness effects, and the comparisons of the laws and
of the means are derived here. -/
theorem maxFitness_law_and_stringency [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 0 < n) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P) {Δx : ℝ} (hΔx : 0 ≤ Δx) :
    (∀ nlow ≤ n, ∀ rlow rhigh : ℝ, 0 < rlow → 0 < rhigh →
      (∀ i : Fin n, HasLaw (Y i) (expMeasure (if (i : ℕ) < nlow then rlow else rhigh)) P) →
      ∀ t, P.real {ω | maxFitness Δx nlow Y ω ≤ t} =
        cdf (expMeasure rlow) (t + Δx) ^ nlow * cdf (expMeasure rhigh) t ^ (n - nlow)) ∧
    ∀ r : ℝ, 0 < r → (∀ i, HasLaw (Y i) (expMeasure r) P) →
      ∫ ω, maxFitness Δx 0 Y ω ∂P = harm n / r ∧
      ∀ nlow : ℕ, (∀ ω, maxFitness Δx nlow Y ω ≤ maxFitness Δx 0 Y ω) ∧
        (∀ t, P.real {ω | maxFitness Δx 0 Y ω ≤ t} ≤ P.real {ω | maxFitness Δx nlow Y ω ≤ t}) ∧
        ∫ ω, maxFitness Δx nlow Y ω ∂P ≤ ∫ ω, maxFitness Δx 0 Y ω ∂P ∧
        (0 < Δx → 1 ≤ nlow →
          ∫ ω, maxFitness Δx nlow Y ω ∂P < ∫ ω, maxFitness Δx 0 Y ω ∂P) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun nlow hnlow rlow rhigh hlow hhigh hlaw t => ?_, fun r hr hlaw => ?_⟩
  · -- The law of the maximum: a product of shifted exponential distribution functions.
    set c : Fin n → ℝ := fun i => if (i : ℕ) < nlow then Δx else 0
    have hindX : iIndepFun (fun i => (fun y : ℝ => y - c i) ∘ Y i) P :=
      hind.comp (fun i (y : ℝ) => y - c i) fun i => measurable_id.sub_const _
    have hprod := hindX.measureReal_iSup_le t
    have hfactor (i : Fin n) : P.real {ω | ((fun y : ℝ => y - c i) ∘ Y i) ω ≤ t} =
        if (i : ℕ) < nlow then cdf (expMeasure rlow) (t + Δx) else cdf (expMeasure rhigh) t := by
      have h := (hlaw i).measureReal_eq (p := fun y => y ≤ t + c i) measurableSet_Iic
      simp only [Function.comp_apply, sub_le_iff_le_add]
      rw [h, show {y : ℝ | y ≤ t + c i} = Iic (t + c i) from rfl]
      by_cases hi : (i : ℕ) < nlow
      · have := isProbabilityMeasure_expMeasure hlow
        simp only [c, hi, ↓reduceIte]
        exact (cdf_eq_real _ _).symm
      · have := isProbabilityMeasure_expMeasure hhigh
        simp only [c, hi, ↓reduceIte, add_zero]
        exact (cdf_eq_real _ _).symm
    change P.real {ω | ⨆ i, ((fun y : ℝ => y - c i) ∘ Y i) ω ≤ t} = _
    rw [hprod, prod_congr rfl fun i _ => hfactor i, prod_ite, prod_const, prod_const,
      Fin.card_filter_val_lt, min_eq_right hnlow]
    congr 1
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), Fin.card_filter_val_lt,
      min_eq_right hnlow, card_univ, Fintype.card_fin]
  · have hint : ∀ i, Integrable (Y i) P := fun i => (hlaw i).integrable_of_expMeasure hr
    have hle := maxFitness_le_maxFitness_zero (Y := Y) hn hΔx
    have hint' := integrable_maxFitness hn hY hint Δx
    have hzero : maxFitness Δx 0 Y = fun ω => ⨆ i, Y i ω := by
      funext ω
      simp [maxFitness]
    refine ⟨?_, fun nlow => ⟨hle nlow, fun t => ?_, integral_mono (hint' nlow) (hint' 0)
      (hle nlow), fun hΔ hnlow => ?_⟩⟩
    · rw [hzero, integral_iSup_of_hasLaw_expMeasure hr hY hlaw hind, Fintype.card_fin, harm]
    · exact measureReal_mono fun ω (hω : maxFitness Δx 0 Y ω ≤ t) => (hle nlow ω).trans hω
    · -- The event `Y 0 > 1 ≥ Y i` for `i ≠ 0` has positive probability, and there the split
      -- loses.
      set i₀ : Fin n := ⟨0, hn⟩
      set s : Fin n → Set ℝ := fun i => if i = i₀ then Ioi 1 else Iic 1
      set E := ⋂ i, Y i ⁻¹' s i
      have hE : P E ≠ 0 := by
        have := isProbabilityMeasure_expMeasure hr
        rw [hind.meas_iInter fun i => ⟨s i, by by_cases h : i = i₀ <;> simp [s, h,
          measurableSet_Ioi, measurableSet_Iic], rfl⟩]
        refine prod_ne_zero_iff.2 fun i _ => ?_
        have hmeas : MeasurableSet (s i) := by
          by_cases h : i = i₀ <;> simp [s, h, measurableSet_Ioi, measurableSet_Iic]
        have hmap : P (Y i ⁻¹' s i) = expMeasure r (s i) := by
          rw [← Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable hmeas, (hlaw i).map_eq]
        rw [hmap]
        have hcdf : (expMeasure r).real (Iic 1) = 1 - Real.exp (-(r * 1)) := by
          rw [← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left zero_le_one]
        have hpos : 0 < (expMeasure r).real (s i) := by
          by_cases h : i = i₀
          · simp only [s, h, ↓reduceIte]
            rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hcdf]
            simpa using Real.exp_pos (-r)
          · simp only [s, h, ↓reduceIte]
            rw [hcdf, sub_pos, Real.exp_lt_one_iff, mul_one, neg_lt_zero]
            exact hr
        exact fun h0 => hpos.ne' (by rw [measureReal_def, h0, ENNReal.toReal_zero])
      have hsupp :
          E ⊆ Function.support fun ω => maxFitness Δx 0 Y ω - maxFitness Δx nlow Y ω := by
        intro ω hω
        simp only [E, Set.mem_iInter, Set.mem_preimage] at hω
        have h0 : 1 < Y i₀ ω := by simpa [s] using hω i₀
        have hb : BddAbove (range fun j : Fin n => Y j ω - if (j : ℕ) < 0 then Δx else 0) :=
          (Set.finite_range _).bddAbove
        have hM0 : Y i₀ ω ≤ maxFitness Δx 0 Y ω := by
          refine le_trans ?_ (le_ciSup hb i₀)
          simp
        have hMlt : maxFitness Δx nlow Y ω < Y i₀ ω := by
          obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
            (f := fun j : Fin n => Y j ω - if (j : ℕ) < nlow then Δx else 0)
          rw [maxFitness, ← hi]
          by_cases h : i = i₀
          · subst h
            have : ((i₀ : Fin n) : ℕ) < nlow := by simp [i₀]; omega
            simp only [this, ↓reduceIte]
            linarith
          · have h1 : Y i ω ≤ 1 := by simpa [s, h] using hω i
            split_ifs <;> linarith
        simp only [Function.mem_support]
        linarith
      have hnn : 0 ≤ᵐ[P] fun ω => maxFitness Δx 0 Y ω - maxFitness Δx nlow Y ω :=
        Filter.Eventually.of_forall fun ω => sub_nonneg.2 (hle nlow ω)
      have hpos := (integral_pos_iff_support_of_nonneg_ae hnn ((hint' 0).sub (hint' nlow))).2
        (pos_iff_ne_zero.2 fun h => hE (measure_mono_null hsupp h))
      rw [integral_sub (hint' 0) (hint' nlow), sub_pos] at hpos
      exact hpos

end Domains.Biology.PopulationGenetics.SelectionStringency
