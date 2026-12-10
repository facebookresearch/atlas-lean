/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Linkage
public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Nat.Choose.Sum

/-!
# Drift-corrected haplotype moments in the two-locus Wright–Fisher model

Haplotype transition laws, unconditional and conditional means, and an explicit bound
for their drift-corrected approximation.

Source: J. Terhorst, C. Schlötterer and Y. S. Song, "Multi-locus analysis of genomic time
series data from experimental evolution", PLoS Genetics 11 (2015), e1005069,
https://doi.org/10.1371/journal.pgen.1005069, Equations (8)–(9), Lemma 1 and the Remark
following Corollary 2, with proofs in S1 Text.
-/

@[expose] public section

namespace WantedExt.Biology.DriftCorrectedHaplotypeMomentsWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage

/-- Haplotype frequencies indexed in the order `A₁B₁`, `A₁B₀`, `A₀B₁`, `A₀B₀` by
`(true, true)`, `(true, false)`, `(false, true)`, `(false, false)`. -/
abbrev Frequencies := Bool × Bool → ℝ

/-- Recombination signs `(-1, 1, 1, -1)` in haplotype order. -/
def epsilon (i : Bool × Bool) : ℝ := if i.1 = i.2 then -1 else 1

/-- One generation: recombine, sample `2N` gametes with the existing multinomial law,
then divide the counts by `2N`. Outside normalized nonnegative states or `0 ≤ r ≤ 1`,
the extension is the point mass at the input. The result below assumes `N > 0`. -/
noncomputable def transition (N : ℕ) (r : ℝ) (z : Frequencies) : PMF Frequencies := by
  classical
  exact if h : (∀ i, 0 ≤ z i) ∧ (∑ i, z i = 1) ∧ 0 ≤ r ∧ r ≤ 1 then
    (multinomial (2 * N) (recombine r z)
      (recombine_nonneg h.1 h.2.2.1 h.2.2.2) (sum_recombine h.2.1 r)).map
        (fun counts i => (counts i : ℝ) / (2 * (N : ℝ)))
  else PMF.pure z

/-- Law at generation `t` of the time-homogeneous Markov chain started at `z`. -/
noncomputable def generationLaw (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies) :
    PMF Frequencies :=
  (fun p : PMF Frequencies => p.bind (transition N r))^[t] (PMF.pure z)

/-- Expected frequency of haplotype `i` at generation `t`. -/
noncomputable def mean (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies) (i : Bool × Bool) : ℝ :=
  ∫ x, x i ∂(generationLaw N r t z).toMeasure

/-- Joint law of the states at generations `t` and `t + u`, using the Markov transition. -/
noncomputable def twoGenerationLaw (N : ℕ) (r : ℝ) (t u : ℕ) (z : Frequencies) :
    PMF (Frequencies × Frequencies) :=
  (generationLaw N r t z).bind fun x =>
    (generationLaw N r u x).map fun y => (x, y)

/-- Expected haplotype frequency at `t + u` conditional on the state at `t` being `x`.
The theorem restricts to atoms of positive probability, avoiding conditioning on null events. -/
noncomputable def conditionalMean (N : ℕ) (r : ℝ) (t u : ℕ) (z x : Frequencies)
    (i : Bool × Bool) : ℝ :=
  ∫ p, p.2 i ∂((twoGenerationLaw N r t u z).toMeasure[|{p | p.1 = x}])

/-- First-order recombination expansion retaining the mixed drift correction `r/(2N)`:
`z i + epsilon i * t * r * linkageDiseq z * (1 - (t - 1) / (4 * N))`, with `t` and `N` cast to
`ℝ`. Subtraction of one is in `ℝ`, including at `t = 0`. -/
noncomputable def driftCorrectedMean (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies)
    (i : Bool × Bool) : ℝ :=
  z i + epsilon i * (t : ℝ) * r * linkageDiseq z *
    (1 - ((t : ℝ) - 1) / (4 * (N : ℝ)))

/-- An explicit bound on discarded terms,
`|linkageDiseq z| * (r ^ 2 * t.choose 2 + r / (2 * N) ^ 2 * t.choose 3)`, with `N` and the
binomial coefficients cast to `ℝ`: second order in `r`, or second order in `1/(2N)` multiplied
by `r`. The binomial coefficients express the growth with elapsed time. -/
noncomputable def remainderBound (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies) : ℝ :=
  |linkageDiseq z| *
    (r ^ 2 * (t.choose 2 : ℝ) + r / (2 * (N : ℝ)) ^ 2 * (t.choose 3 : ℝ))

private lemma finite_integrable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (hp : p.support.Finite) (f : α → ℝ) :
    Integrable f p.toMeasure := by
  have h : IntegrableOn f p.support p.toMeasure := .of_finite hp
  simpa only [IntegrableOn, PMF.restrict_toMeasure_support] using h

private lemma finite_integral {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (s : Finset α)
    (hp : p.support ⊆ s) (f : α → ℝ) :
    ∫ a, f a ∂p.toMeasure = ∑ a ∈ s, (p a).toReal * f a := by
  classical
  have hr : p.toMeasure.restrict s = p.toMeasure := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    apply (p.toMeasure_apply_eq_zero_iff s.measurableSet.compl).2
    exact Set.disjoint_left.2 fun a ha hna => hna (hp ha)
  rw [← hr, setIntegral_finset s IntegrableOn.finset]
  congr 1
  ext a
  rw [measureReal_def, p.toMeasure_apply_singleton a (measurableSet_singleton a)]
  rfl

private lemma finite_bind_integral {α β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (s : Finset α) (hp : p.support ⊆ s)
    (q : α → PMF β) (hq : ∀ a, (q a).support.Finite) (f : β → ℝ) :
    ∫ b, f b ∂(p.bind q).toMeasure =
      ∑ a ∈ s, (p a).toReal * ∫ b, f b ∂(q a).toMeasure := by
  classical
  have hm : (p.bind q).toMeasure = ∑ a ∈ s, p a • (q a).toMeasure := by
    ext b hb
    rw [PMF.toMeasure_bind_apply p q b hb, sum_apply _ _ _]
    simp only [smul_apply, smul_eq_mul]
    apply tsum_eq_sum
    intro a ha
    have hpa : p a = 0 := by
      by_contra hn
      exact ha (hp hn)
    simp [hpa]
  rw [hm, integral_finsetSum_measure]
  · simp only [integral_smul_measure, smul_eq_mul]
  · intro a ha
    exact (finite_integrable (q a) (hq a) f).smul_measure (p.apply_ne_top a)

private lemma finite_map_integral {α β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (s : Finset α) (hp : p.support ⊆ s)
    (g : α → β) (f : β → ℝ) :
    ∫ b, f b ∂(p.map g).toMeasure = ∑ a ∈ s, (p a).toReal * f (g a) := by
  classical
  change ∫ b, f b ∂(p.bind (fun a => PMF.pure (g a))).toMeasure = _
  rw [finite_bind_integral p s hp _ (fun a => by simp) f]
  simp [PMF.toMeasure_pure]

private lemma multinomial_support (M : ℕ) (p : Frequencies)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    (multinomial M p hp₀ hp₁).support ⊆
      ((Finset.piAntidiag (Finset.univ : Finset (Bool × Bool)) M :
        Finset (Bool × Bool → ℕ)) : Set (Bool × Bool → ℕ)) := by
  intro a ha
  by_contra hn
  change multinomial M p hp₀ hp₁ a ≠ 0 at ha
  exact ha (by simp [multinomial_apply, multinomialReal_of_notMem hn])

private lemma transition_finite (N : ℕ) (r : ℝ) (z : Frequencies) :
    (transition N r z).support.Finite := by
  classical
  unfold transition
  split_ifs with h
  · rw [PMF.support_map]
    apply Set.Finite.image
    exact (Finset.finite_toSet _).subset (multinomial_support _ _ _ _)
  · simp

private lemma generation_finite (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies) :
    (generationLaw N r t z).support.Finite := by
  induction t with
  | zero => simp [generationLaw]
  | succ t ih =>
    change ((fun p : PMF Frequencies => p.bind (transition N r))^[t + 1]
      (PMF.pure z)).support.Finite
    rw [Function.iterate_succ_apply', PMF.support_bind]
    exact ih.biUnion (fun x _ => transition_finite N r x)

private lemma transition_integral (N : ℕ) (r : ℝ) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (f : Frequencies → ℝ) :
    ∫ x, f x ∂(transition N r z).toMeasure =
      ∑ a ∈ Finset.piAntidiag Finset.univ (2 * N),
        multinomialReal (2 * N) (recombine r z) a *
          f (fun i => (a i : ℝ) / (2 * (N : ℝ))) := by
  classical
  unfold transition
  rw [dite_eq_left ⟨hz₀, hz₁, hr₀, hr₁⟩,
    finite_map_integral _ _ (multinomial_support _ _ _ _)]
  simp only [multinomial_apply,
    ENNReal.toReal_ofReal (multinomialReal_nonneg (recombine_nonneg hz₀ hr₀ hr₁) _)]

private lemma transition_mean (N : ℕ) (hN : 0 < N) (r : ℝ) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (i : Bool × Bool) :
    ∫ x, x i ∂(transition N r z).toMeasure =
      z i + epsilon i * r * linkageDiseq z := by
  rw [transition_integral N r z hz₀ hz₁ hr₀ hr₁]
  have hden : (2 * (N : ℝ)) ≠ 0 := by positivity
  simp_rw [← mul_div_assoc, mul_comm (multinomialReal _ _ _) ( _ : ℝ)]
  rw [← Finset.sum_div, sum_mul_multinomialReal (sum_recombine hz₁ r)
    (recombine_nonneg hz₀ hr₀ hr₁)]
  push_cast
  rw [mul_div_cancel_left₀ _ hden, recombine_eq_sub hz₁ r i]
  unfold epsilon
  split_ifs <;> ring

private lemma transition_mixed (N : ℕ) (hN : 0 < N) (r : ℝ) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (i j : Bool × Bool) (hij : i ≠ j) :
    ∫ x, x i * x j ∂(transition N r z).toMeasure =
      (1 - 1 / (2 * (N : ℝ))) * recombine r z i * recombine r z j := by
  rw [transition_integral N r z hz₀ hz₁ hr₀ hr₁]
  have hden : (2 * (N : ℝ)) ≠ 0 := by positivity
  simp_rw [div_mul_div_comm, ← mul_div_assoc,
    mul_comm (multinomialReal _ _ _) ((_ : ℝ) * _)]
  rw [← Finset.sum_div]
  simp_rw [← mul_assoc]
  rw [sum_mul_mul_multinomialReal_of_ne (sum_recombine hz₁ r)
    (recombine_nonneg hz₀ hr₀ hr₁) hij]
  push_cast
  field_simp

private lemma transition_diseq (N : ℕ) (hN : 0 < N) (r : ℝ) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∫ x, linkageDiseq x ∂(transition N r z).toMeasure =
      ((1 - r) * (1 - 1 / (2 * (N : ℝ)))) * linkageDiseq z := by
  simp only [linkageDiseq]
  rw [integral_sub
    (finite_integrable _ (transition_finite N r z) _)
    (finite_integrable _ (transition_finite N r z) _),
    transition_mixed N hN r z hz₀ hz₁ hr₀ hr₁ _ _ (by decide),
    transition_mixed N hN r z hz₀ hz₁ hr₀ hr₁ _ _ (by decide)]
  have h := linkageDiseq_recombine hz₁ r
  unfold linkageDiseq at h
  linear_combination (1 - 1 / (2 * (N : ℝ))) * h

private lemma transition_state (N : ℕ) (hN : 0 < N) (r : ℝ) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (x : Frequencies) (hx : x ∈ (transition N r z).support) :
    (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) := by
  classical
  unfold transition at hx
  rw [dite_eq_left ⟨hz₀, hz₁, hr₀, hr₁⟩, PMF.mem_support_map_iff] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  have ha' := (Finset.mem_piAntidiag.1 (multinomial_support _ _ _ _ ha)).1
  have hden : (2 * (N : ℝ)) ≠ 0 := by positivity
  constructor
  · intro i
    positivity
  · rw [← Finset.sum_div]
    have hs : ∑ i, (a i : ℝ) = 2 * (N : ℝ) := by exact_mod_cast ha'
    rw [hs, div_self hden]

private lemma generation_state (N : ℕ) (hN : 0 < N) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) (t : ℕ) (x : Frequencies)
    (hx : x ∈ (generationLaw N r t z).support) :
    (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) := by
  induction t generalizing x with
  | zero =>
    have he : x = z := by simpa [generationLaw] using hx
    subst x
    exact ⟨hz₀, hz₁⟩
  | succ t ih =>
    change x ∈ ((fun p : PMF Frequencies => p.bind (transition N r))^[t + 1]
      (PMF.pure z)).support at hx
    rw [Function.iterate_succ_apply', PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hs := ih y hy
    exact transition_state N hN r y hs.1 hs.2 hr₀ hr₁ x hxy

private lemma generation_succ (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies) :
    generationLaw N r (t + 1) z = (generationLaw N r t z).bind (transition N r) := by
  exact Function.iterate_succ_apply' _ t _

private lemma generation_moments (N : ℕ) (hN : 0 < N) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) (t : ℕ) :
    (∫ x, linkageDiseq x ∂(generationLaw N r t z).toMeasure =
      ((1 - r) * (1 - 1 / (2 * (N : ℝ)))) ^ t * linkageDiseq z) ∧
    (∀ i, mean N r t z i = z i + epsilon i * r * linkageDiseq z *
      ∑ k ∈ Finset.range t, ((1 - r) * (1 - 1 / (2 * (N : ℝ)))) ^ k) := by
  classical
  induction t with
  | zero => simp [generationLaw, mean, PMF.toMeasure_pure]
  | succ t ih =>
    let p := generationLaw N r t z
    let hs := generation_finite N r t z
    let s := hs.toFinset
    have hp : p.support ⊆ s := fun x hx => hs.mem_toFinset.2 hx
    have hC : ∫ x, linkageDiseq x ∂(generationLaw N r (t + 1) z).toMeasure =
        ((1 - r) * (1 - 1 / (2 * (N : ℝ)))) * ∫ x, linkageDiseq x ∂p.toMeasure := by
      rw [generation_succ, finite_bind_integral p s hp _
        (transition_finite N r)]
      rw [finite_integral p s hp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hx' : p x = 0
      · simp [hx']
      · have hstate := generation_state N hN r hr₀ hr₁ z hz₀ hz₁ t x hx'
        rw [transition_diseq N hN r x hstate.1 hstate.2 hr₀ hr₁]
        ring
    constructor
    · rw [hC, ih.1, pow_succ]
      ring
    · intro i
      have hmean : mean N r (t + 1) z i = mean N r t z i +
          epsilon i * r * ∫ x, linkageDiseq x ∂p.toMeasure := by
        unfold mean
        rw [generation_succ, finite_bind_integral p s hp _ (transition_finite N r)]
        rw [finite_integral p s hp, finite_integral p s hp,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hx' : p x = 0
        · simp [hx']
        · have hstate := generation_state N hN r hr₀ hr₁ z hz₀ hz₁ t x hx'
          rw [transition_mean N hN r x hstate.1 hstate.2 hr₀ hr₁]
          ring
      rw [hmean, ih.1, ih.2 i, Finset.sum_range_succ]
      ring

private lemma conditional_law (p : PMF Frequencies) (q : Frequencies → PMF Frequencies)
    (x : Frequencies) (hx : p x ≠ 0) :
    (p.bind (fun a => (q a).map (fun b => (a, b)))).toMeasure[|{a | a.1 = x}] =
      ((q x).map (fun b => (x, b))).toMeasure := by
  classical
  let joint := p.bind (fun a => (q a).map (fun b => (a, b)))
  let event : Set (Frequencies × Frequencies) := {a | a.1 = x}
  have he : MeasurableSet event := measurable_fst (measurableSet_singleton x)
  have hmap (a : Frequencies) : Measurable (fun b : Frequencies => (a, b)) :=
    measurable_const.prodMk measurable_id
  have hr : joint.toMeasure.restrict event =
      p x • ((q x).map (fun b => (x, b))).toMeasure := by
    ext s hs
    rw [Measure.restrict_apply hs, PMF.toMeasure_bind_apply _ _ _ (hs.inter he)]
    rw [tsum_eq_single x]
    · simp only [smul_apply, smul_eq_mul]
      congr 1
      rw [PMF.toMeasure_map_apply _ _ _ (hmap x)
        (hs.inter he),
        PMF.toMeasure_map_apply _ _ _ (hmap x) hs]
      congr 1
      ext y
      simp [event]
    · intro a ha
      have hz : ((q a).map (fun b => (a, b))).toMeasure (s ∩ event) = 0 := by
        rw [PMF.toMeasure_map_apply _ _ _ (hmap a)
          (hs.inter he)]
        have hempty : (fun b : Frequencies => (a, b)) ⁻¹' (s ∩ event) = ∅ := by
          ext b
          simp [event, ha]
        rw [hempty, measure_empty]
      rw [hz, mul_zero]
  have hm : joint.toMeasure event = p x := by
    have h := congrArg (fun μ : Measure (Frequencies × Frequencies) => μ Set.univ) hr
    simpa only [Measure.restrict_apply_univ, smul_apply, measure_univ,
      smul_eq_mul, mul_one] using h
  change (joint.toMeasure event)⁻¹ • joint.toMeasure.restrict event = _
  rw [hm, hr, smul_smul, ENNReal.inv_mul_cancel hx (p.apply_ne_top x), one_smul]

private lemma conditional_mean_eq (N : ℕ) (r : ℝ) (t u : ℕ) (z x : Frequencies)
    (hx : generationLaw N r t z x ≠ 0) (i : Bool × Bool) :
    conditionalMean N r t u z x i = mean N r u x i := by
  classical
  let hs := generation_finite N r u x
  have hp : (generationLaw N r u x).support ⊆ hs.toFinset :=
    fun y hy => hs.mem_toFinset.2 hy
  unfold conditionalMean twoGenerationLaw
  rw [conditional_law _ _ x hx, finite_map_integral _ hs.toFinset hp]
  exact (finite_integral _ hs.toFinset hp (fun y => y i)).symm

private lemma power_remainder (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (k : ℕ) :
    0 ≤ (1 - a) ^ k - (1 - (k : ℝ) * a) ∧
      (1 - a) ^ k - (1 - (k : ℝ) * a) ≤ (k.choose 2 : ℝ) * a ^ 2 := by
  have hl := one_add_mul_le_pow (a := -a) (by linarith) k
  have hl' : 1 - (k : ℝ) * a ≤ (1 - a) ^ k := by
    simpa only [mul_neg, ← sub_eq_add_neg] using hl
  refine ⟨sub_nonneg.2 hl', ?_⟩
  clear hl hl'
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := mul_le_mul_of_nonneg_right
      (by linarith : (1 - a) ^ k ≤ 1 - (k : ℝ) * a + (k.choose 2 : ℝ) * a ^ 2)
      (sub_nonneg.2 ha₁)
    rw [pow_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (k.choose 2)) (pow_nonneg ha₀ 3)]

private lemma q_power_bound (r a : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (k : ℕ) :
    |((1 - r) * (1 - a)) ^ k - (1 - (k : ℝ) * a)| ≤
      (k : ℝ) * r + (k.choose 2 : ℝ) * a ^ 2 := by
  let q := (1 - r) * (1 - a)
  have hq₀ : 0 ≤ q := mul_nonneg (sub_nonneg.2 hr₁) (sub_nonneg.2 ha₁)
  have hq₁ : q ≤ 1 := by dsimp [q]; nlinarith
  have hb : |q - (1 - a)| ≤ r := by
    rw [abs_of_nonpos (by dsimp [q]; nlinarith)]
    dsimp [q]
    nlinarith
  have hmax : max |q| |1 - a| ≤ 1 := by
    rw [abs_of_nonneg hq₀, abs_of_nonneg (sub_nonneg.2 ha₁)]
    exact max_le hq₁ (by linarith)
  have hp : |q ^ k - (1 - a) ^ k| ≤ (k : ℝ) * r := by
    calc
      _ ≤ |q - (1 - a)| * (k : ℝ) * max |q| |1 - a| ^ (k - 1) := abs_pow_sub_pow_le _ _ _
      _ ≤ r * (k : ℝ) * 1 := by
        gcongr
        exact pow_le_one₀ (by positivity) hmax
      _ = _ := by ring
  have he := power_remainder a ha₀ ha₁ k
  calc
    _ ≤ |q ^ k - (1 - a) ^ k| + |(1 - a) ^ k - (1 - (k : ℝ) * a)| := abs_sub_le _ _ _
    _ ≤ (k : ℝ) * r + (k.choose 2 : ℝ) * a ^ 2 := by
      rw [abs_of_nonneg he.1]
      exact add_le_add hp he.2

private lemma sum_choose (t n : ℕ) :
    ∑ k ∈ Finset.range t, (k.choose n : ℝ) = (t.choose (n + 1) : ℝ) := by
  norm_cast
  cases t with
  | zero => simp
  | succ t =>
    rw [← Nat.sum_Icc_choose t n]
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · intro k hk hkn
      apply Nat.choose_eq_zero_of_lt
      simp only [Finset.mem_Icc, Finset.mem_range] at hk hkn
      omega

private lemma geometric_remainder (r a : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (t : ℕ) :
    |(∑ k ∈ Finset.range t, ((1 - r) * (1 - a)) ^ k) -
      ((t : ℝ) - (t.choose 2 : ℝ) * a)| ≤
      r * (t.choose 2 : ℝ) + a ^ 2 * (t.choose 3 : ℝ) := by
  have hk : ∑ k ∈ Finset.range t, (k : ℝ) = (t.choose 2 : ℝ) := by
    simpa only [Nat.choose_one_right] using sum_choose t 1
  have hlin : ∑ k ∈ Finset.range t, (1 - (k : ℝ) * a) =
      (t : ℝ) - (t.choose 2 : ℝ) * a := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hk]
    simp
  rw [← hlin, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range t,
        |((1 - r) * (1 - a)) ^ k - (1 - (k : ℝ) * a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range t, ((k : ℝ) * r + (k.choose 2 : ℝ) * a ^ 2) :=
      Finset.sum_le_sum fun k _ => q_power_bound r a hr₀ hr₁ ha₀ ha₁ k
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hk, sum_choose t 2]
      ring

private lemma mean_bound (N : ℕ) (hN : 0 < N) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) (t : ℕ) (i : Bool × Bool) :
    |mean N r t z i - driftCorrectedMean N r t z i| ≤ remainderBound N r t z := by
  let a : ℝ := 1 / (2 * (N : ℝ))
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNN : (N : ℝ) ≠ 0 := by positivity
  have ha₀ : 0 ≤ a := by positivity
  have ha₁ : a ≤ 1 := by
    dsimp [a]
    apply (div_le_one (by positivity)).2
    linarith
  have he := geometric_remainder r a hr₀ (by linarith) ha₀ ha₁ t
  have hm := (generation_moments N hN r hr₀ (by linarith) z hz₀ hz₁ t).2 i
  have hdc : driftCorrectedMean N r t z i = z i + epsilon i * r * linkageDiseq z *
      ((t : ℝ) - (t.choose 2 : ℝ) * a) := by
    rw [driftCorrectedMean, Nat.cast_choose_two]
    dsimp [a]
    field_simp
    ring
  have hdif : mean N r t z i - driftCorrectedMean N r t z i =
      epsilon i * r * linkageDiseq z *
        ((∑ k ∈ Finset.range t, ((1 - r) * (1 - a)) ^ k) -
          ((t : ℝ) - (t.choose 2 : ℝ) * a)) := by
    rw [hm, hdc]
    dsimp [a]
    ring
  have heps : |epsilon i| = 1 := by unfold epsilon; split_ifs <;> norm_num
  rw [hdif, abs_mul, abs_mul, abs_mul, heps, abs_of_nonneg hr₀, one_mul]
  calc
    _ ≤ r * |linkageDiseq z| *
        (r * (t.choose 2 : ℝ) + a ^ 2 * (t.choose 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = remainderBound N r t z := by
      unfold remainderBound
      dsimp [a]
      ring

/-- Drift-corrected haplotype means for two neutral biallelic loci in a Wright–Fisher
population of `2N` gametes, with `N > 0`, recombination fraction `0 ≤ r ≤ 1/2`, and a
nonnegative normalized initial frequency vector. Recombination uses `recombine`, equivalently
`z + r * linkageDiseq z * epsilon` by `recombine_eq_sub`; drift uses `multinomial`.

Both the initial mean and the conditional mean have the displayed drift-corrected expansion,
with the explicit second-order remainder bound above. Conditioning is stated at every
positive-probability state of the canonical Markov chain; this specifies the conditional
expectation almost surely. The bounds hold at every elapsed time, but grow quadratically
and cubically; the source intends the approximation for `t ≪ 1/r` (and `u ≪ 1/r` for the
conditional formula), with the drift remainder also controlled by the bound.

Source: J. Terhorst, C. Schlötterer and Y. S. Song, "Multi-locus analysis of genomic time
series data from experimental evolution", PLoS Genetics 11 (2015), e1005069,
https://doi.org/10.1371/journal.pgen.1005069, Equations (8)–(9), Lemma 1 and the Remark
following Corollary 2, with proofs in S1 Text. The remainder bound is a quantitative
form of the truncation: for `q = (1-r)(1-1/(2N))`, sum the bounds
`|q^k - (1-k/(2N))| ≤ k*r + choose(k,2)/(2N)^2`. -/
public theorem driftCorrectedHaplotypeMoments (N : ℕ) (hN : 0 < N) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) :
    (∀ (t : ℕ) (i : Bool × Bool),
      |mean N r t z i - driftCorrectedMean N r t z i| ≤ remainderBound N r t z) ∧
    (∀ (t u : ℕ) (i : Bool × Bool) (x : Frequencies),
      generationLaw N r t z x ≠ 0 →
      |conditionalMean N r t u z x i - driftCorrectedMean N r u x i| ≤
        remainderBound N r u x)
    := by
  constructor
  · intro t i
    exact mean_bound N hN r hr₀ hr₁ z hz₀ hz₁ t i
  · intro t u i x hx
    rw [conditional_mean_eq N r t u z x hx i]
    have hs := generation_state N hN r hr₀ (by linarith) z hz₀ hz₁ t x hx
    exact mean_bound N hN r hr₀ hr₁ x hs.1 hs.2 u i

end WantedExt.Biology.DriftCorrectedHaplotypeMomentsWanted
