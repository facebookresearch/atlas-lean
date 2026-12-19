/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialThinning
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Characterizing a Poisson count by its binomial splitting

Under independent marking with a fixed probability strictly between zero and one, independence
of the retained and discarded counts forces the original count to be Poisson. Only the slices
with zero or one discarded item are needed to recover the successive total-count masses.
-/

noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory unitInterval
namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℕ}
variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {p : I}

private abbrev cell (X Y : Ω → ℕ) (a b : ℕ) := X ⁻¹' {a} ∩ Y ⁻¹' {b}
private abbrev mass (ν : Measure ℕ) (n : ℕ) := ν.real {n}

omit [IsProbabilityMeasure ν] in
private lemma split_atom (h : HasLaw (fun ω ↦ (X ω + Y ω, X ω)) (ν ⊗ₘ binomialKernel p) P)
    (a b : ℕ) : P.real (cell X Y a b) =
      mass ν (a + b) * ((a + b).choose a) * (p : ℝ) ^ a * (1 - (p : ℝ)) ^ b := by
  let f (ω : Ω) := (X ω + Y ω, X ω)
  have hs : cell X Y a b = f ⁻¹' ({a + b} ×ˢ {a}) := by
    ext ω; simp only [cell, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, f]
    omega
  have hm : MeasurableSet (({a + b} : Set ℕ) ×ˢ {a}) := .prod (.singleton _) (.singleton _)
  rw [hs, measureReal_def, ← Measure.map_apply_of_aemeasurable h.aemeasurable hm, h.map_eq,
    Measure.compProd_apply_prod (.singleton _) (.singleton _), lintegral_singleton,
    ENNReal.toReal_mul]
  change (binomial (a + b) p).real {a} * mass ν (a + b) = _
  rw [binomial_real_singleton, Nat.add_sub_cancel_left]; ring

private lemma has_pos_atom (ν : Measure ℕ) [IsProbabilityMeasure ν] : ∃ n, 0 < mass ν n := by
  by_contra! hn
  have he : ν = 0 := Measure.ext_of_measureReal_singleton (fun n ↦ by
    rw [show ν.real {n} = 0 from le_antisymm (hn n) measureReal_nonneg]; simp)
  simpa [he] using (probReal_univ (μ := ν))

private lemma positive_zero (h : HasLaw (fun ω ↦ (X ω + Y ω, X ω)) (ν ⊗ₘ binomialKernel p) P)
    (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (hi : IndepFun X Y P) : 0 < mass ν 0 := by
  have := h.isProbabilityMeasure
  obtain ⟨n, hn⟩ := has_pos_atom ν
  have hX : 0 < P.real (X ⁻¹' {0}) := by
    apply lt_of_lt_of_le _ (measureReal_mono (inter_subset_left : cell X Y 0 n ⊆ _))
    rw [split_atom h]
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]
    positivity
  have hY : 0 < P.real (Y ⁻¹' {0}) := by
    apply lt_of_lt_of_le _ (measureReal_mono (inter_subset_right : cell X Y n 0 ⊆ _))
    rw [split_atom h]
    simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero]
    positivity
  have he := congrArg ENNReal.toReal (hi.measure_inter_preimage_eq_mul {0} {0}
    (measurableSet_singleton _) (measurableSet_singleton _))
  rw [ENNReal.toReal_mul] at he
  change P.real (cell X Y 0 0) = P.real (X ⁻¹' {0}) * P.real (Y ⁻¹' {0}) at he
  simpa [split_atom h] using (he.symm ▸ mul_pos hX hY : 0 < P.real (cell X Y 0 0))

private lemma law_from_rec (ν : Measure ℕ) [IsProbabilityMeasure ν] (r : ℝ≥0)
    (rec : ∀ n : ℕ, mass ν (n + 1) * (n + 1 : ℕ) = mass ν n * r) : ν = poissonMeasure r := by
  let c : ℝ≥0 := ⟨mass ν 0 / Real.exp (-(r : ℝ)),
    div_nonneg measureReal_nonneg (Real.exp_pos _).le⟩
  have formula (n) : mass ν n = mass ν 0 * (r : ℝ) ^ n / n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := rec n; rw [ih] at e; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp at e ⊢; linear_combination e
  have he : ν = c • poissonMeasure r := by
    apply Measure.ext_of_measureReal_singleton; intro n
    rw [measureReal_nnreal_smul_apply, poissonMeasure_real_singleton]; change mass ν n = _
    rw [formula]; change _ = (mass ν 0 / Real.exp (-(r : ℝ))) * _
    field_simp
  have hz := congrArg (fun m : Measure ℕ ↦ m.real univ) he
  simp only [measureReal_nnreal_smul_apply, probReal_univ, mul_one] at hz
  have hc : c = 1 := NNReal.eq hz.symm
  simpa only [hc, one_smul] using he

/-- **The first two discarded-count slices determine a Poisson law.**
Let $X,Y$ be the retained and discarded parts of a count with law $\nu$ under binomial
thinning with $0<p<1$. Write $J(i,j)$ for the probability of $(X,Y)=(i,j)$. If the total
has positive mass at zero and $J(n,1)J(0,0)=J(n,0)J(0,1)$ for every $n$, then $\nu$ is
Poisson with rate $\nu\{1\}/\nu\{0\}$. No moment assumption is needed.

Source: R. M. Assunção and P. A. Ferrari, *Detection of spatial pattern through independence
of thinned processes*, [§2, (6) and proof of Lemma 1, pp. 4–5](https://arxiv.org/pdf/math/0103104#page=4),
use the joint masses and independence to obtain recurrences for the marginals. The criterion
using just two slices and the rate formula in terms of the total's masses are derived here. -/
public theorem poissonMeasure_of_split_slices
    (h : HasLaw (fun ω ↦ (X ω + Y ω, X ω)) (ν ⊗ₘ binomialKernel p) P)
    (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (h0 : 0 < ν.real {0})
    (hs : ∀ n : ℕ, P.real (X ⁻¹' {n} ∩ Y ⁻¹' {1}) * P.real (X ⁻¹' {0} ∩ Y ⁻¹' {0}) =
      P.real (X ⁻¹' {n} ∩ Y ⁻¹' {0}) * P.real (X ⁻¹' {0} ∩ Y ⁻¹' {1})) :
    ν = poissonMeasure (Real.toNNReal (ν.real {1} / ν.real {0})) := by
  apply law_from_rec; intro n
  have H := hs n
  change P.real (cell X Y n 1) * P.real (cell X Y 0 0) =
    P.real (cell X Y n 0) * P.real (cell X Y 0 1) at H
  simp only [split_atom h, Nat.add_zero, Nat.zero_add, Nat.choose_succ_self_right,
    Nat.choose_self, Nat.cast_one, pow_zero, pow_one, mul_one] at H
  rw [Real.coe_toNNReal _ (div_nonneg measureReal_nonneg h0.le)]
  apply (mul_right_cancel₀ (show mass ν 0 ≠ 0 from h0.ne'))
  field_simp [h0.ne']; apply mul_right_cancel₀ (show (p : ℝ) ^ n * (1 - p) ≠ 0 from by positivity)
  linear_combination H

private lemma indep_of_poisson_total {r : ℝ≥0}
    (h : HasLaw (fun ω ↦ (X ω + Y ω, X ω)) (poissonMeasure r ⊗ₘ binomialKernel p) P) :
    IndepFun X Y P := by
  have := h.isProbabilityMeasure
  let a := poissonMeasure (unitInterval.toNNReal p * r)
  let b := poissonMeasure (unitInterval.toNNReal (unitInterval.symm p) * r)
  have ht : HasLaw (fun z : ℕ × ℕ ↦ (z.2, z.1 - z.2)) (a.prod b)
      (poissonMeasure r ⊗ₘ binomialKernel p) :=
    ⟨(measurable_of_countable _).aemeasurable, poissonBinomialSplit_eq_prod r p⟩
  have hj : HasLaw (fun ω ↦ (X ω, Y ω)) (a.prod b) P := by
    simpa only [Function.comp_def, Nat.add_sub_cancel_left] using ht.comp h
  exact (indepFun_iff_hasLaw_prodMk_prod (μ := a) (ν := b)
    (measurePreserving_fst.hasLaw.comp hj) (measurePreserving_snd.hasLaw.comp hj)).2 hj

/-- **Moran's characterization by independent thinning.**
Given the total count $X+Y$ with law $\nu$, retain each of its items with a fixed probability
$0<p<1$, so that $X$ has the binomial conditional law. The retained and discarded counts are
independent if and only if $\nu$ is Poisson. No finite-mean assumption is required, and the
point mass at zero is included as the Poisson law of rate zero.

Sources:
- P. A. P. Moran, *A characteristic property of the Poisson distribution*,
  [theorem, p. 206](https://doi.org/10.1017/S0305004100027535), characterizes the individual
  Poisson laws of independent parts with overlapping supports via binomial conditioning on
  their sum. We use only a fixed interior marking probability.
- R. M. Assunção and P. A. Ferrari, *Detection of spatial pattern through independence of
  thinned processes*, [§2, (2)–(6) and Lemma 1, pp. 3–5](https://arxiv.org/pdf/math/0103104#page=3),
  state the fixed-probability characterization for a total with positive finite mean.
  The proof here includes rate zero and assumes no moment bound. -/
public theorem indepFun_split_iff_poissonMeasure
    (h : HasLaw (fun ω ↦ (X ω + Y ω, X ω)) (ν ⊗ₘ binomialKernel p) P)
    (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    IndepFun X Y P ↔ ∃ r : ℝ≥0, ν = poissonMeasure r := by
  constructor
  · intro hi
    refine ⟨_, poissonMeasure_of_split_slices h hp hq (positive_zero h hp hq hi) (fun n ↦ ?_)⟩
    have factor (a b : ℕ) : P.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) =
        P.real (X ⁻¹' {a}) * P.real (Y ⁻¹' {b}) := by
      simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal
        (hi.measure_inter_preimage_eq_mul {a} {b} (.singleton _) (.singleton _))
    simp only [factor]; ring
  · rintro ⟨r, rfl⟩; exact indep_of_poisson_total h

/-- **Independent retained and discarded counts in the binomial-kernel experiment.**
Draw $N$ from any probability law on the natural numbers and then $K$ from the binomial law
with $N$ trials and retention probability $0<p<1$. The coordinates $K$ and $N-K$ are
independent precisely for Poisson input laws, including rate zero.

Source: R. M. Assunção and P. A. Ferrari, *Detection of spatial pattern through independence
of thinned processes*, [§2, (6) and Lemma 1, p. 4](https://arxiv.org/pdf/math/0103104#page=4),
for the positive-finite-mean count characterization. This sampling-kernel formulation without
a moment hypothesis follows here. -/
public theorem indepFun_binomialKernel_sub_iff_poissonMeasure (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    IndepFun Prod.snd (fun z : ℕ × ℕ ↦ z.1 - z.2) (ν ⊗ₘ binomialKernel p) ↔
      ∃ r : ℝ≥0, ν = poissonMeasure r := by
  apply indepFun_split_iff_poissonMeasure _ hp hq
  have hs : ∀ᵐ z : ℕ × ℕ ∂(ν ⊗ₘ binomialKernel p), z.2 ≤ z.1 := by
    apply Measure.ae_compProd_of_ae_ae (Set.to_countable _).measurableSet
    apply ae_of_all; intro n
    exact ae_le_of_hasLaw_binomial (X := id) ⟨aemeasurable_id, Measure.map_id⟩
  apply (show HasLaw id (ν ⊗ₘ binomialKernel p) (ν ⊗ₘ binomialKernel p) from
    ⟨aemeasurable_id, Measure.map_id⟩).congr
  filter_upwards [hs] with z hz; exact Prod.ext (Nat.add_sub_of_le hz) rfl

end ProbabilityTheory
