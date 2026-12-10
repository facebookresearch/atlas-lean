/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.CoveringRademacher
public import MathlibExt.Probability.UniformLawsSeparable
import Mathlib.MeasureTheory.Integral.Pi
import MathlibExt.Probability.Concentration.McDiarmidPi

/-!
# Rademacher generalization bounds

An indexed measurable function class `F : ι → Z → ℝ` with values in a closed
interval `Set.Icc a b`, pointwise separable (`PointwiseSeparable F`), over a
probability measure `P` (`IsProbabilityMeasure P`), at sample size `n` with
`0 < n` where the theorems require it, and confidence parameter `δ` with `0 < δ`.
The endpoint order `a ≤ b` is assumed only by the concentration theorem
`populationRademacher_le_empirical_add_highProb`, which needs no `0 < n` hypothesis.

Write `E` for `∫ z, F i z ∂P`, `emp` for `(n : ℝ)⁻¹ * ∑ k, F i (S k)`,
`R_n` for `populationRademacher P F n`, `R_S` for the empirical
`rademacherComplexity (sampleValues (Set.range F) S)`, and `Pⁿ` for
`Measure.pi fun _ : Fin n => P`. Each `highProb` result below concludes
`1 - δ ≤ Pⁿ.real` of its stated event, except
`rademacher_erm_excessRisk_empirical_highProb`. The finite-class corollary takes
`[0, 1]`-valued losses on a finite index type, with no separability
hypothesis; the covering corollary assumes `|F i z| ≤ B` and a uniform
`empiricalCoveringNumber α … ≤ N` bound. The empirical ERM bound instead
upper-bounds by `δ` the real-valued outer measure `.real` of the bad sample set,
which need not be measurable. The two concentration results for the uniform gaps themselves,
`supOneSidedGap_le_integral_add_highProb` and `supOneSidedGap_two_sided_highProb`, take losses
with values in `Set.Icc 0 L`, with `0 < L`, assume the measurability of the gaps they bound instead
of pointwise separability, and take `δ ∈ Set.Ioc 0 1`.

Main results:

* `supOneSidedGap`: one-sided uniform gap `sup_{i : ι} (𝔼_P[F i] - (1/n) ∑ₖ F i (S k))`.
* `populationRademacher`: population complexity `𝔼_{S ∼ Pⁿ}[R(F ∘ S)]`.
* `measurable_supOneSidedGap_of_pointwiseSeparable`: measurability of `supOneSidedGap P F`.
* `measurable_rademacherComplexity_sampleValues_of_pointwiseSeparable`: measurable `S ↦ R_S`.
* `integral_supOneSidedGap_le_two_mul_populationRademacher`: expected `supOneSidedGap ≤2R_n`.
* `integral_erm_excessRisk_le_two_mul_populationRademacher`: expected ERM excess over `i₀`, `≤2R_n`.
* `supOneSidedGap_le_integral_add_highProb`: ≥1-δ, gap at most its mean `+L√(log(1/δ)/(2*n))`.
* `supOneSidedGap_two_sided_highProb`: ≥1-δ, each one-sided gap is at most its mean
  `+L√(log(2/δ)/(2*n))`.
* `populationRademacher_le_empirical_add_highProb`: ≥1-δ,`R_n≤R_S+(b-a)√(log(1/δ)/(2*n))`.
* `rademacher_generalization_population_highProb`: ≥1-δ,`∀i,E≤emp+2R_n+(b-a)√(log(1/δ)/(2*n))`.
* `rademacher_generalization_empirical_highProb`: ≥1-δ,`∀i,E≤emp+2R_S+3(b-a)√(log(2/δ)/(2*n))`.
* `rademacher_erm_excessRisk_empirical_highProb`: bad .real≤δ:`Eĥ-Ei₀>2R_S+4(b-a)√(log(3/δ)/(2*n))`.
* `rademacher_generalization_finite_highProb`: [0,1]fin:`∀i,E≤emp+2√(2log|ι|/n)+√(log(1/δ)/(2*n))`.
* `rademacher_generalization_covering_highProb`: |F|≤B:`E≤emp+2(α+B√(2logN/n))+2B√(log(1/δ)/(2*n))`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Rademacher

open MeasureTheory Real
open MathlibExt.Probability.UniformLawsWanted (PointwiseSeparable)
open scoped NNReal

/-- The one-sided uniform generalization gap
`sup_{i : ι} (𝔼_P[F i] - (1/n) ∑ₖ F i (S k))` of an indexed function class `F` on a sample `S`. -/
noncomputable def supOneSidedGap {Z ι : Type*} [MeasurableSpace Z] (P : Measure Z)
    (F : ι → Z → ℝ) {n : ℕ} (S : Fin n → Z) : ℝ :=
  ⨆ i : ι, (∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k, F i (S k)

/-- The population (expected) Rademacher complexity `𝔼_{S ∼ Pⁿ}[R(F ∘ S)]` of an indexed function
class `F` at sample size `n`, built on `rademacherComplexity` and `sampleValues`. -/
noncomputable def populationRademacher {Z ι : Type*} [MeasurableSpace Z] (P : Measure Z)
    (F : ι → Z → ℝ) (n : ℕ) : ℝ :=
  ∫ S, rademacherComplexity (sampleValues (Set.range F) S) ∂(Measure.pi fun _ : Fin n => P)

/-- Absolute value bound for points of a closed interval. -/
private theorem abs_le_of_mem_Icc {x a b : ℝ} (h : x ∈ Set.Icc a b) :
    |x| ≤ |a| + |b| := by
  rw [Set.mem_Icc] at h
  rw [abs_le]
  have hna : -|a| ≤ a := neg_le_of_abs_le (le_refl _)
  exact ⟨by linarith [h.1, hna, abs_nonneg b],
    by linarith [h.2, le_abs_self b, abs_nonneg a]⟩

/-- A real family with a uniform upper bound is bounded above. -/
private theorem bddAbove_range_of_le {ι : Type*} {g : ι → ℝ} {B : ℝ}
    (hub : ∀ i, g i ≤ B) : BddAbove (Set.range g) :=
  ⟨B, by rintro _ ⟨i, rfl⟩; exact hub i⟩

/-- Two suprema of pointwise `δ`-close bounded families are `δ`-close. -/
private theorem abs_iSup_sub_iSup_le {ι : Type*} {g h : ι → ℝ}
    (hg : BddAbove (Set.range g)) (hh : BddAbove (Set.range h)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hgh : ∀ i, |g i - h i| ≤ δ) :
    |(⨆ i, g i) - ⨆ i, h i| ≤ δ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hι
    rw [iSup_of_isEmpty, iSup_of_isEmpty, sub_zero, abs_zero]
    exact hδ
  · have := hι
    rw [abs_le]
    constructor
    · have hle : ∀ i, h i ≤ (⨆ i, g i) + δ := fun i => by
        have h1 := (abs_le.1 (hgh i)).1
        have h2 := le_ciSup hg i
        linarith
      have := ciSup_le hle
      linarith
    · have hle : ∀ i, g i ≤ (⨆ i, h i) + δ := fun i => by
        have h1 := (abs_le.1 (hgh i)).2
        have h2 := le_ciSup hh i
        linarith
      have := ciSup_le hle
      linarith

/-- A supremum of a family bounded in absolute value is bounded in absolute value. -/
private theorem abs_iSup_le {ι : Type*} {g : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i, |g i| ≤ B) : |⨆ i, g i| ≤ B := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hι
    rw [iSup_of_isEmpty, abs_zero]
    exact hB
  · have := hι
    obtain ⟨i⟩ := hι
    have hub : BddAbove (Set.range g) :=
      bddAbove_range_of_le fun j => (le_abs_self _).trans (hg j)
    rw [abs_le]
    exact ⟨(neg_le_of_abs_le (hg i)).trans (le_ciSup hub i),
      ciSup_le fun j => (le_abs_self _).trans (hg j)⟩

/-- Supremum over a type equals the supremum over a sequentially dense subtype. -/
private theorem iSup_eq_subtype_of_dense {ι : Type*} {g : ι → ℝ} {s : Set ι} {B : ℝ}
    (hub : ∀ i, g i ≤ B)
    (hdense : ∀ i, ∃ seq : ℕ → ι, (∀ m, seq m ∈ s) ∧
      Filter.Tendsto (fun m => g (seq m)) Filter.atTop (nhds (g i))) :
    ⨆ i, g i = ⨆ j : s, g ↑j := by
  have hubI : BddAbove (Set.range g) := bddAbove_range_of_le hub
  have hubS : BddAbove (Set.range fun j : s => g ↑j) :=
    bddAbove_range_of_le fun j => hub j.1
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hι
    have : IsEmpty ↥s := not_nonempty_iff.mp fun h => by
      obtain ⟨j⟩ := h
      exact IsEmpty.false j.1
    rw [iSup_of_isEmpty, iSup_of_isEmpty]
  · have := hι
    obtain ⟨i0⟩ := hι
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      obtain ⟨seq, hmem, hconv⟩ := hdense i
      exact le_of_tendsto hconv
        (Filter.Eventually.of_forall fun m => le_ciSup hubS ⟨seq m, hmem m⟩)
    · rcases isEmpty_or_nonempty s with hs | hs
      · have := hs
        obtain ⟨seq, hmem, _⟩ := hdense i0
        exact False.elim (IsEmpty.false (show ↥s from ⟨seq 0, hmem 0⟩))
      · have := hs
        exact ciSup_le fun j => le_ciSup hubI j.1

/-- Expectations of interval-valued functions lie in the interval. -/
private theorem integral_mem_Icc {Z ι : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ} (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) (i : ι) :
    (∫ z, F i z ∂P) ∈ Set.Icc a b := by
  have hInt : Integrable (F i) P :=
    Integrable.of_mem_Icc a b (hF i).aemeasurable
      (Filter.Eventually.of_forall (hbound i))
  have ha : (∫ _z : Z, a ∂P) = a := by simp [integral_const, probReal_univ]
  have hb : (∫ _z : Z, b ∂P) = b := by simp [integral_const, probReal_univ]
  rw [Set.mem_Icc, ← ha, ← hb]
  exact ⟨integral_mono (integrable_const a) hInt fun z => (hbound i z).1,
    integral_mono hInt (integrable_const b) fun z => (hbound i z).2⟩

/-- Empirical means of interval-valued functions are bounded. -/
private theorem abs_empiricalMean_le {Z ι : Type*} {F : ι → Z → ℝ} {a b : ℝ}
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) {n : ℕ} (S : Fin n → Z) (i : ι) :
    |(n : ℝ)⁻¹ * ∑ k, F i (S k)| ≤ |a| + |b| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    positivity
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hsum : |∑ k, F i (S k)| ≤ n * (|a| + |b|) := by
      calc |∑ k, F i (S k)| ≤ ∑ k, |F i (S k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, (|a| + |b|) :=
          Finset.sum_le_sum fun k _ => abs_le_of_mem_Icc (hbound i (S k))
        _ = n * (|a| + |b|) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR.le)]
    calc (n : ℝ)⁻¹ * |∑ k, F i (S k)| ≤ (n : ℝ)⁻¹ * (n * (|a| + |b|)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnR.le)
      _ = |a| + |b| := by
          rw [← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]

/-- Integrals converge along a pointwise convergent uniformly bounded sequence. -/
private theorem tendsto_integral_of_dense {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ}
    (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) {seq : ℕ → ι} {i : ι}
    (hconv : ∀ z, Filter.Tendsto (fun m => F (seq m) z) Filter.atTop (nhds (F i z))) :
    Filter.Tendsto (fun m => ∫ z, F (seq m) z ∂P) Filter.atTop
      (nhds (∫ z, F i z ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => |a| + |b|) ?_ ?_ ?_ ?_
  · intro m
    exact (hF (seq m)).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    exact abs_le_of_mem_Icc (hbound (seq m) z)
  · exact Filter.Eventually.of_forall hconv

/-- Sign correlations converge along a pointwise convergent sequence. -/
private theorem tendsto_signCorr_of_dense {Z ι : Type*} {F : ι → Z → ℝ} {n : ℕ}
    (ε : Fin n → Bool) (S : Fin n → Z) {seq : ℕ → ι} {i : ι}
    (hconv : ∀ z, Filter.Tendsto (fun m => F (seq m) z) Filter.atTop (nhds (F i z))) :
    Filter.Tendsto (fun m => signCorr ε fun k => F (seq m) (S k)) Filter.atTop
      (nhds (signCorr ε fun k => F i (S k))) := by
  simp only [signCorr]
  exact tendsto_finsetSum _ fun k _ => Filter.Tendsto.const_mul _ (hconv (S k))

/-- A Rademacher sign has absolute value one. -/
private theorem abs_rademacherSign {n : ℕ} (ε : Fin n → Bool) (k : Fin n) :
    |MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign ℝ ε k| =
      1 := by
  have h :=
    MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.norm_rademacherSign
      (𝕜 := ℝ) ε k
  rwa [Real.norm_eq_abs] at h

/-- Sign correlations are bounded by sample size times a coordinate bound. -/
private theorem abs_signCorr_le {n : ℕ} (ε : Fin n → Bool) (v : Fin n → ℝ) {B : ℝ}
    (hv : ∀ k, |v k| ≤ B) : |signCorr ε v| ≤ n * B := by
  unfold signCorr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B) fun k _ => ?_).trans ?_
  · rw [abs_mul, abs_rademacherSign, one_mul]
    exact hv k
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      le_refl]

/-- The correlation supremum over sample values is a supremum over the index type. -/
private theorem supCorr_sampleValues_eq {Z ι : Type*} {F : ι → Z → ℝ} {n : ℕ}
    (S : Fin n → Z) (ε : Fin n → Bool) :
    supCorr (sampleValues (Set.range F) S) ε = ⨆ i, signCorr ε fun k => F i (S k) := by
  have himg : signCorr ε '' sampleValues (Set.range F) S =
      Set.range (fun i => signCorr ε fun k => F i (S k)) := by
    unfold sampleValues
    rw [Set.image_image, ← Set.image_univ (f := F), Set.image_image, Set.image_univ]
  have hrfl : ∀ g : ι → ℝ, sSup (Set.range g) = ⨆ i, g i := fun _ => rfl
  unfold supCorr
  rw [himg]
  exact hrfl _

/-- Measurability of a supremum over a sequentially dense countable subclass. -/
private theorem measurable_iSup_of_dense {α ι : Type*} [MeasurableSpace α]
    {G : ι → α → ℝ} {s : Set ι} (hs : s.Countable)
    (hG : ∀ i, Measurable (G i))
    (hub : ∀ x, ∃ B, ∀ i, G i x ≤ B)
    (hconv : ∀ x i, ∃ seq : ℕ → ι, (∀ m, seq m ∈ s) ∧
      Filter.Tendsto (fun m => G (seq m) x) Filter.atTop (nhds (G i x))) :
    Measurable fun x => ⨆ i, G i x := by
  have := hs.to_subtype
  have heq : ∀ x, (⨆ i, G i x) = ⨆ j : s, G ↑j x := fun x => by
    obtain ⟨B, hB⟩ := hub x
    exact iSup_eq_subtype_of_dense (fun i => hB i) (hconv x)
  rw [funext heq]
  exact Measurable.iSup fun j => hG j.1

/-- Let `P` be a probability measure on the measurable space `Z`, let every `F i` be measurable,
and let `F i z ∈ Set.Icc a b` for all `i` and `z`. Then for any `n : ℕ`, sample `S : Fin n → Z`
and index `i`, the gap term `𝔼_P[F i] - (1/n) ∑ₖ F i (S k)` has absolute value at most
`2 * (|a| + |b|)`. -/
private theorem abs_gap_term_le {Z ι : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ} (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) {n : ℕ} (S : Fin n → Z) (i : ι) :
    |(∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k, F i (S k)| ≤ 2 * (|a| + |b|) := by
  have hE : |(∫ z, F i z ∂P)| ≤ |a| + |b| :=
    abs_le_of_mem_Icc (integral_mem_Icc P hF hbound i)
  have hemp : |(n : ℝ)⁻¹ * ∑ k, F i (S k)| ≤ |a| + |b| :=
    abs_empiricalMean_le hbound S i
  refine (abs_sub _ _).trans ?_
  linarith [hE, hemp]

/-- Measurability of the one-sided uniform generalization gap for a pointwise-separable bounded
class. It assumes a probability measure, measurability of every `F i`, the interval bound and
pointwise separability. -/
theorem measurable_supOneSidedGap_of_pointwiseSeparable {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hsep : PointwiseSeparable F) {n : ℕ} :
    Measurable (supOneSidedGap P F (n := n)) := by
  obtain ⟨s, hs, hdense⟩ := hsep
  change Measurable fun S : Fin n → Z =>
    ⨆ i, ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k, F i (S k))
  refine measurable_iSup_of_dense hs (fun i => ?_) (fun S => ⟨2 * (|a| + |b|), fun i => ?_⟩)
    (fun S i => ?_)
  · exact measurable_const.sub
      (Measurable.const_mul
        (Finset.measurable_sum _ fun k _ => (hF i).comp (measurable_pi_apply k)) _)
  · exact (le_abs_self _).trans (abs_gap_term_le P hF hbound S i)
  · obtain ⟨seq, hmem, hconv⟩ := hdense i
    exact ⟨seq, hmem, (tendsto_integral_of_dense P hF hbound hconv).sub
      (Filter.Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ => hconv (S k)))⟩

/-- Measurability of the empirical Rademacher complexity `S ↦ R(F ∘ S)` for a pointwise-separable
bounded class. It assumes measurability of every `F i`, the interval bound and pointwise
separability. -/
theorem measurable_rademacherComplexity_sampleValues_of_pointwiseSeparable {Z ι : Type*}
    [MeasurableSpace Z] {F : ι → Z → ℝ} {a b : ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hsep : PointwiseSeparable F) {n : ℕ} :
    Measurable (fun S : Fin n → Z => rademacherComplexity (sampleValues (Set.range F) S)) := by
  obtain ⟨s, hs, hdense⟩ := hsep
  have heq : (fun S : Fin n → Z => rademacherComplexity (sampleValues (Set.range F) S)) =
      fun S => (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
        ∑ ε, ⨆ j : s, signCorr ε fun k => F ↑j (S k)) := by
    funext S
    unfold rademacherComplexity
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [supCorr_sampleValues_eq]
    refine iSup_eq_subtype_of_dense (B := ↑n * (|a| + |b|)) (fun i => ?_) (fun i => ?_)
    · refine (le_abs_self _).trans ?_
      exact abs_signCorr_le ε _ fun k => abs_le_of_mem_Icc (hbound i (S k))
    · obtain ⟨seq, hmem, hconv⟩ := hdense i
      exact ⟨seq, hmem, tendsto_signCorr_of_dense ε S hconv⟩
  rw [heq]
  have := hs.to_subtype
  refine Measurable.const_mul
    (Measurable.const_mul (Finset.measurable_sum _ fun ε _ => ?_) _) _
  refine Measurable.iSup fun j => ?_
  unfold signCorr
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.const_mul ((hF _).comp (measurable_pi_apply k)) _

/-- The uniform gap is integrable over the product sample. -/
private theorem integrable_gap {Z ι : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ} (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) (hsep : PointwiseSeparable F) {n : ℕ} :
    Integrable (supOneSidedGap P F (n := n)) (Measure.pi fun _ : Fin n => P) := by
  refine Integrable.of_bound
    (measurable_supOneSidedGap_of_pointwiseSeparable P hF hbound hsep).aestronglyMeasurable
    (2 * (|a| + |b|)) ?_
  refine Filter.Eventually.of_forall fun S => ?_
  change ‖(⨆ i, ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k, F i (S k)))‖ ≤ 2 * (|a| + |b|)
  rw [Real.norm_eq_abs]
  exact abs_iSup_le (by positivity) fun i => abs_gap_term_le P hF hbound S i

/-- The mean of an empirical mean is the expectation. -/
private theorem integral_empiricalMean_eq {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b) {n : ℕ}
    (hn : 0 < n) (i : ι) :
    ∫ S, (n : ℝ)⁻¹ * ∑ k, F i (S k) ∂(Measure.pi fun _ : Fin n => P) =
      ∫ z, F i z ∂P := by
  have hInt : Integrable (F i) P :=
    Integrable.of_mem_Icc a b (hF i).aemeasurable
      (Filter.Eventually.of_forall (hbound i))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcomp : ∀ k : Fin n, Integrable (fun S : Fin n → Z => F i (S k))
      (Measure.pi fun _ : Fin n => P) := fun k =>
    (measurePreserving_eval _ k).integrable_comp_of_integrable hInt
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hcomp k]
  have heval : ∀ k : Fin n, (∫ S, F i (S k) ∂(Measure.pi fun _ : Fin n => P)) =
      ∫ z, F i z ∂P := fun k =>
    integral_comp_eval (μ := fun _ : Fin n => P) (hF i).aestronglyMeasurable
  simp_rw [heval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hnR.ne', one_mul]

/-- The empty set has Rademacher complexity zero. -/
private theorem rademacherComplexity_empty {n : ℕ} :
    rademacherComplexity (∅ : Set (Fin n → ℝ)) = 0 := by
  change (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
    ∑ ε : Fin n → Bool, sSup (signCorr ε '' ∅)) = 0
  simp only [Set.image_empty, Real.sSup_empty, Finset.sum_const_zero, mul_zero]

/-- Population complexity vanishes when every empirical complexity does. -/
private theorem populationRademacher_eq_zero_of_forall {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) {F : ι → Z → ℝ} {n : ℕ}
    (h : ∀ S : Fin n → Z,
      rademacherComplexity (sampleValues (Set.range F) S) = 0) :
    populationRademacher P F n = 0 := by
  change (∫ S, rademacherComplexity (sampleValues (Set.range F) S)
    ∂(Measure.pi fun _ : Fin n => P)) = 0
  simp [h]

/-- **Rademacher symmetrization in expectation** (Shalev-Shwartz and Ben-David, Lemma 26.2;
Mohri, Rostamizadeh and Talwalkar, Theorem 3.3, expectation step): for a pointwise-separable
bounded measurable class `F`, the expected one-sided uniform generalization gap is at most twice
the population Rademacher complexity. It assumes a probability measure, measurability of every
`F i`, the interval bound, pointwise separability and positive sample size. -/
theorem integral_supOneSidedGap_le_two_mul_populationRademacher {Z ι : Type*}
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hsep : PointwiseSeparable F) {n : ℕ} (hn : 0 < n) :
    ∫ S, supOneSidedGap P F S ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * populationRademacher P F n := by
  have hsep0 := hsep
  obtain ⟨s, hs, hdense⟩ := hsep
  have := hs.to_subtype
  set μ := Measure.pi fun _ : Fin n => P
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hι
    have hgap0' : ∀ S : Fin n → Z, supOneSidedGap P F S = 0 := fun S => by
      unfold supOneSidedGap
      exact iSup_of_isEmpty _
    have hgap0 : (∫ S, supOneSidedGap P F S ∂μ) = 0 := by simp [hgap0']
    have hrange : Set.range F = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨i, _, rfl⟩
      exact IsEmpty.false i
    have hR0 : ∀ S : Fin n → Z,
        rademacherComplexity (sampleValues (Set.range F) S) = 0 := fun S => by
      rw [hrange]
      unfold sampleValues
      rw [Set.image_empty]
      exact rademacherComplexity_empty
    have hRn0 : populationRademacher P F n = 0 :=
      populationRademacher_eq_zero_of_forall P hR0
    rw [hgap0, hRn0]
    norm_num
  · have := hι
    set D : (Fin n → Z) × (Fin n → Z) → ℝ := fun p => ⨆ i,
      ((n : ℝ)⁻¹ * ∑ k, F i (p.2 k) - (n : ℝ)⁻¹ * ∑ k, F i (p.1 k))
    have hInt : ∀ i, Integrable (F i) P := fun i =>
      Integrable.of_mem_Icc a b (hF i).aemeasurable
        (Filter.Eventually.of_forall (hbound i))
    have hDterm : ∀ (p : (Fin n → Z) × (Fin n → Z)) i,
        |(n : ℝ)⁻¹ * ∑ k, F i (p.2 k) - (n : ℝ)⁻¹ * ∑ k, F i (p.1 k)| ≤
          2 * (|a| + |b|) := by
      intro p i
      have h1 := abs_empiricalMean_le hbound p.2 i
      have h2 := abs_empiricalMean_le hbound p.1 i
      refine (abs_sub _ _).trans ?_
      linarith
    have hDmeas : Measurable D := by
      change Measurable fun p : (Fin n → Z) × (Fin n → Z) => ⨆ i,
        ((n : ℝ)⁻¹ * ∑ k, F i (p.2 k) - (n : ℝ)⁻¹ * ∑ k, F i (p.1 k))
      refine measurable_iSup_of_dense hs (fun i => ?_) (fun p => ⟨2 * (|a| + |b|),
        fun i => ?_⟩) (fun p i => ?_)
      · exact Measurable.sub
          (Measurable.const_mul (Finset.measurable_sum _ fun k _ =>
            (hF i).comp ((measurable_pi_apply k).comp measurable_snd)) _)
          (Measurable.const_mul (Finset.measurable_sum _ fun k _ =>
            (hF i).comp ((measurable_pi_apply k).comp measurable_fst)) _)
      · exact (le_abs_self _).trans (hDterm p i)
      · obtain ⟨seq, hmem, hconv⟩ := hdense i
        exact ⟨seq, hmem, (Filter.Tendsto.const_mul _
          (tendsto_finsetSum _ fun k _ => hconv (p.2 k))).sub
          (Filter.Tendsto.const_mul _
            (tendsto_finsetSum _ fun k _ => hconv (p.1 k)))⟩
    have hDabs : ∀ p, |D p| ≤ 2 * (|a| + |b|) := by
      intro p
      change |(⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (p.2 k) -
        (n : ℝ)⁻¹ * ∑ k, F i (p.1 k)))| ≤ _
      exact abs_iSup_le (by positivity) (fun i => hDterm p i)
    have hDint : Integrable D (μ.prod μ) :=
      Integrable.of_bound hDmeas.aestronglyMeasurable (2 * (|a| + |b|))
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]; exact hDabs p)
    have hDleft : ∀ S, Integrable (fun S' => D (S, S')) μ := fun S =>
      Integrable.of_bound (hDmeas.comp measurable_prodMk_left).aestronglyMeasurable
        (2 * (|a| + |b|)) (Filter.Eventually.of_forall fun S' => by
          rw [Real.norm_eq_abs]; exact hDabs (S, S'))
    have hGapInt : Integrable (supOneSidedGap P F (n := n)) μ :=
      integrable_gap P hF hbound hsep0
    have hCmeas : ∀ t, Measurable fun (S : Fin n → Z) =>
        supCorr (sampleValues (Set.range F) S) t := by
      intro t
      have heq : ∀ (S : Fin n → Z), supCorr (sampleValues (Set.range F) S) t =
          ⨆ j : s, signCorr t fun k => F ↑j (S k) := fun S => by
        rw [supCorr_sampleValues_eq]
        refine iSup_eq_subtype_of_dense (B := ↑n * (|a| + |b|)) (fun i => ?_) (fun i => ?_)
        · refine (le_abs_self _).trans ?_
          exact abs_signCorr_le t _ fun k => abs_le_of_mem_Icc (hbound i (S k))
        · obtain ⟨seq, hmem, hconv⟩ := hdense i
          exact ⟨seq, hmem, tendsto_signCorr_of_dense t S hconv⟩
      rw [funext heq]
      refine Measurable.iSup fun j => ?_
      unfold signCorr
      exact Finset.measurable_sum _ fun k _ =>
        Measurable.const_mul ((hF _).comp (measurable_pi_apply k)) _
    have hCbnd : ∀ (S : Fin n → Z) s,
        |supCorr (sampleValues (Set.range F) S) s| ≤ n * (|a| + |b|) := by
      intro S s
      rw [supCorr_sampleValues_eq]
      refine abs_iSup_le (by positivity) fun i => ?_
      exact abs_signCorr_le s _ fun k => abs_le_of_mem_Icc (hbound i (S k))
    have hCint : ∀ s, Integrable (fun (S : Fin n → Z) =>
        supCorr (sampleValues (Set.range F) S) s) μ := fun s =>
      Integrable.of_bound (hCmeas s).aestronglyMeasurable (↑n * (|a| + |b|))
        (Filter.Eventually.of_forall fun S => by
          rw [Real.norm_eq_abs]; exact hCbnd S s)
    have h1 : ∀ S, supOneSidedGap P F S ≤ ∫ S', D (S, S') ∂μ := by
      intro S
      change (⨆ i, ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k, F i (S k))) ≤ _
      refine ciSup_le fun i => ?_
      have hEmpInt : Integrable (fun S' : Fin n → Z =>
          (n : ℝ)⁻¹ * ∑ k, F i (S' k)) μ :=
        (integrable_finsetSum _ fun k _ =>
          (measurePreserving_eval _ k).integrable_comp_of_integrable (hInt i)).const_mul _
      have hrepr : (∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k, F i (S k) =
          ∫ S', ((n : ℝ)⁻¹ * ∑ k, F i (S' k) - (n : ℝ)⁻¹ * ∑ k, F i (S k)) ∂μ := by
        rw [integral_sub hEmpInt (integrable_const _), integral_const, probReal_univ,
          one_smul, integral_empiricalMean_eq P hF hbound hn i]
      rw [hrepr]
      refine integral_mono (hEmpInt.sub (integrable_const _)) (hDleft S) fun S' => ?_
      have hDeq : D (S, S') =
          (⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (S' k) - (n : ℝ)⁻¹ * ∑ k, F i (S k))) := rfl
      rw [hDeq]
      exact le_ciSup
        (bddAbove_range_of_le fun j => (le_abs_self _).trans (hDterm (S, S') j)) i
    have h2 : (∫ S, supOneSidedGap P F S ∂μ) ≤ ∫ p, D p ∂(μ.prod μ) := by
      rw [integral_prod _ hDint]
      exact integral_mono hGapInt hDint.integral_prod_left h1
    -- step 3: for each sign vector, exchange coordinates with sign `-1`
    have h3 : ∀ s : Fin n → Bool, (∫ p, D p ∂(μ.prod μ)) ≤ (n : ℝ)⁻¹ *
        ((∫ S, supCorr (sampleValues (Set.range F) S) (flipSigns s) ∂μ) +
          ∫ S, supCorr (sampleValues (Set.range F) S) s ∂μ) := by
      intro s
      let τ : Fin n → Z × Z → Z × Z := fun k q => if s k then q else q.swap
      have hτ : ∀ k, MeasurePreserving (τ k) (P.prod P) (P.prod P) := by
        intro k
        by_cases hk : s k
        · rw [show τ k = id from funext fun q => by simp [τ, hk]]
          exact MeasurePreserving.id _
        · rw [show τ k = Prod.swap from funext fun q => by simp [τ, hk]]
          exact Measure.measurePreserving_swap
      set e := MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin n)
      have he : MeasurePreserving e (Measure.pi fun _ => P.prod P) (μ.prod μ) :=
        measurePreserving_arrowProdEquivProdArrow Z Z (Fin n) (fun _ => P) (fun _ => P)
      let T : (Fin n → Z) × (Fin n → Z) → (Fin n → Z) × (Fin n → Z) :=
        fun p => e (fun k => τ k (e.symm p k))
      have hT : MeasurePreserving T (μ.prod μ) (μ.prod μ) :=
        he.comp ((measurePreserving_pi _ _ hτ).comp he.symm)
      have hubC2 : ∀ (p : (Fin n → Z) × (Fin n → Z)), BddAbove
          (Set.range fun j => signCorr s fun k => F j (p.2 k)) := fun p =>
        bddAbove_range_of_le fun j => (le_abs_self _).trans
          (abs_signCorr_le s _ fun k => abs_le_of_mem_Icc (hbound j (p.2 k)))
      have hubC1 : ∀ (p : (Fin n → Z) × (Fin n → Z)), BddAbove
          (Set.range fun j => signCorr (flipSigns s) fun k => F j (p.1 k)) :=
        fun p =>
        bddAbove_range_of_le fun j => (le_abs_self _).trans
          (abs_signCorr_le _ _ fun k => abs_le_of_mem_Icc (hbound j (p.1 k)))
      have hDT : ∀ p, D (T p) ≤ (n : ℝ)⁻¹ *
          (supCorr (sampleValues (Set.range F) p.1) (flipSigns s) +
            supCorr (sampleValues (Set.range F) p.2) s) := by
        intro p
        change (⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i ((T p).2 k) -
          (n : ℝ)⁻¹ * ∑ k, F i ((T p).1 k))) ≤ _
        refine ciSup_le fun i => ?_
        have hterm : ∀ k, F i ((T p).2 k) - F i ((T p).1 k) =
            (if s k then (1 : ℝ) else -1) * F i (p.2 k) -
              (if s k then (1 : ℝ) else -1) * F i (p.1 k) := by
          intro k
          by_cases hk : s k
          · simp [T, τ, e, hk, MeasurableEquiv.arrowProdEquivProdArrow]
          · simp [T, τ, e, hk, MeasurableEquiv.arrowProdEquivProdArrow]
            ring
        have hbody : (n : ℝ)⁻¹ * ∑ k, F i ((T p).2 k) -
            (n : ℝ)⁻¹ * ∑ k, F i ((T p).1 k) =
            (n : ℝ)⁻¹ * ((∑ k, (if s k then (1 : ℝ) else -1) * F i (p.2 k)) -
              ∑ k, (if s k then (1 : ℝ) else -1) * F i (p.1 k)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun k _ => hterm k
        have hXle : (∑ k, (if s k then (1 : ℝ) else -1) * F i (p.2 k)) ≤
            supCorr (sampleValues (Set.range F) p.2) s := by
          have hrfl : (∑ k, (if s k then (1 : ℝ) else -1) * F i (p.2 k)) =
              signCorr s fun k => F i (p.2 k) := rfl
          rw [hrfl, supCorr_sampleValues_eq]
          exact le_ciSup (hubC2 p) i
        have hYle : -(∑ k, (if s k then (1 : ℝ) else -1) * F i (p.1 k)) ≤
            supCorr (sampleValues (Set.range F) p.1) (flipSigns s) := by
          have hY : -(∑ k, (if s k then (1 : ℝ) else -1) * F i (p.1 k)) =
              signCorr (flipSigns s) fun k => F i (p.1 k) := by
            change -(signCorr s (fun k => F i (p.1 k))) = _
            rw [← signCorr_flipSigns]
          rw [hY, supCorr_sampleValues_eq]
          exact le_ciSup (hubC1 p) i
        rw [hbody]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
        linarith [hXle, hYle]
      have hAfst : Integrable (fun p : (Fin n → Z) × (Fin n → Z) =>
          supCorr (sampleValues (Set.range F) p.1) (flipSigns s)) (μ.prod μ) :=
        (hCint (flipSigns s)).comp_fst μ
      have hBsnd : Integrable (fun p : (Fin n → Z) × (Fin n → Z) =>
          supCorr (sampleValues (Set.range F) p.2) s) (μ.prod μ) :=
        (hCint s).comp_snd μ
      calc ∫ p, D p ∂(μ.prod μ) = ∫ p, D (T p) ∂(μ.prod μ) := by
            conv_lhs => rw [← hT.map_eq]
            exact integral_map hT.measurable.aemeasurable
              (by rw [hT.map_eq]; exact hDmeas.aestronglyMeasurable)
        _ ≤ ∫ p, (n : ℝ)⁻¹ * (supCorr (sampleValues (Set.range F) p.1)
            (flipSigns s) + supCorr (sampleValues (Set.range F) p.2) s)
            ∂(μ.prod μ) :=
            integral_mono (hT.integrable_comp_of_integrable hDint)
              ((hAfst.add hBsnd).const_mul _) hDT
        _ = (n : ℝ)⁻¹ * ((∫ S, supCorr (sampleValues (Set.range F) S)
            (flipSigns s) ∂μ) +
            ∫ S, supCorr (sampleValues (Set.range F) S) s ∂μ) := by
            rw [integral_const_mul, integral_add hAfst hBsnd,
              integral_fun_fst
                (fun S => supCorr (sampleValues (Set.range F) S) (flipSigns s)),
              integral_fun_snd
                (fun S => supCorr (sampleValues (Set.range F) S) s)]
            simp only [probReal_univ, one_smul]
    -- step 4: average over the sign vectors
    have hcard : ((2 : ℝ) ^ n)⁻¹ * ∑ _s : Fin n → Bool, ∫ p, D p ∂(μ.prod μ) =
        ∫ p, D p ∂(μ.prod μ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    have hRn : populationRademacher P F n = (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
        ∑ s, ∫ S, supCorr (sampleValues (Set.range F) S) s ∂μ) := by
      change (∫ S, (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
        ∑ s, supCorr (sampleValues (Set.range F) S) s) ∂μ) = _
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun s _ => hCint s]
    have hflip : (∑ s, ∫ S, supCorr (sampleValues (Set.range F) S) (flipSigns s) ∂μ) =
        ∑ s, ∫ S, supCorr (sampleValues (Set.range F) S) s ∂μ :=
      sum_flipSigns
        (fun t => ∫ S, supCorr (sampleValues (Set.range F) S) t ∂μ)
    refine h2.trans ?_
    rw [← hcard, hRn]
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ _s : Fin n → Bool, ∫ p, D p ∂(μ.prod μ)
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ s, ((n : ℝ)⁻¹ *
          ((∫ S, supCorr (sampleValues (Set.range F) S) (flipSigns s) ∂μ) +
            ∫ S, supCorr (sampleValues (Set.range F) S) s ∂μ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => h3 s) ?_
          positivity
      _ = 2 * ((n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
          ∑ s, ∫ S, supCorr (sampleValues (Set.range F) S) s ∂μ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hflip]
          ring

/-- Let `P` be a probability measure on the measurable space `Z`, let every `F i` be measurable,
and let `F i z ∈ Set.Icc a b` for all `i` and `z`. Then for any `n : ℕ`, sample `S : Fin n → Z`
and index `i`, the gap term `𝔼_P[F i] - (1/n) ∑ₖ F i (S k)` is at most the one-sided uniform
gap `supOneSidedGap P F S`. -/
private theorem le_supOneSidedGap {Z ι : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ} (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) {n : ℕ} (S : Fin n → Z) (i : ι) :
    (∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k, F i (S k) ≤ supOneSidedGap P F S :=
  le_ciSup (bddAbove_range_of_le fun j =>
    (le_abs_self _).trans (abs_gap_term_le P hF hbound S j)) i

/-- **Expected ERM excess-risk bound** (Shalev-Shwartz and Ben-David, Theorem 26.3): for an ERM
rule `A` whose population risk is a.e. strongly measurable on the sample space, the expected excess
risk over any fixed comparator `i₀` is at most twice the population Rademacher complexity. It
assumes a probability measure, measurability of every `F i`, the interval bound, pointwise
separability, positive sample size, the ERM and measurability assumptions and a fixed
comparator. -/
theorem integral_erm_excessRisk_le_two_mul_populationRademacher {Z ι : Type*}
    [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hsep : PointwiseSeparable F) {n : ℕ} (hn : 0 < n) (A : (Fin n → Z) → ι)
    (hA_erm : ∀ S j, (n : ℝ)⁻¹ * ∑ k, F (A S) (S k) ≤ (n : ℝ)⁻¹ * ∑ k, F j (S k))
    (hA_meas : AEStronglyMeasurable (fun S => ∫ z, F (A S) z ∂P)
      (Measure.pi fun _ : Fin n => P))
    (i₀ : ι) :
    ∫ S, ((∫ z, F (A S) z ∂P) - ∫ z, F i₀ z ∂P) ∂(Measure.pi fun _ : Fin n => P) ≤
      2 * populationRademacher P F n := by
  set μ := Measure.pi fun _ : Fin n => P
  have hGapInt : Integrable (supOneSidedGap P F (n := n)) μ :=
    integrable_gap P hF hbound hsep
  have hAL : Integrable (fun S => ∫ z, F (A S) z ∂P) μ :=
    Integrable.of_bound hA_meas (|a| + |b|)
      (Filter.Eventually.of_forall fun S => by
        rw [Real.norm_eq_abs]
        exact abs_le_of_mem_Icc (integral_mem_Icc P hF hbound (A S)))
  have hExcessInt : Integrable
      (fun S => (∫ z, F (A S) z ∂P) - ∫ z, F i₀ z ∂P) μ :=
    hAL.sub (integrable_const _)
  have hEmp0 : Integrable (fun S : Fin n → Z => (n : ℝ)⁻¹ * ∑ k, F i₀ (S k)) μ :=
    (integrable_finsetSum _ fun k _ =>
      (measurePreserving_eval _ k).integrable_comp_of_integrable
        (Integrable.of_mem_Icc a b (hF i₀).aemeasurable
          (Filter.Eventually.of_forall (hbound i₀)))).const_mul _
  have hRestInt : Integrable (fun S : Fin n → Z =>
      ((n : ℝ)⁻¹ * ∑ k, F i₀ (S k)) - ∫ z, F i₀ z ∂P) μ :=
    hEmp0.sub (integrable_const _)
  have hpoint : ∀ S, ((∫ z, F (A S) z ∂P) - ∫ z, F i₀ z ∂P) ≤
      supOneSidedGap P F S +
        (((n : ℝ)⁻¹ * ∑ k, F i₀ (S k)) - ∫ z, F i₀ z ∂P) := by
    intro S
    have hAS : (∫ z, F (A S) z ∂P) - (n : ℝ)⁻¹ * ∑ k, F (A S) (S k) ≤
        supOneSidedGap P F S :=
      le_supOneSidedGap P hF hbound S (A S)
    have hERM : (n : ℝ)⁻¹ * ∑ k, F (A S) (S k) ≤
        (n : ℝ)⁻¹ * ∑ k, F i₀ (S k) := hA_erm S i₀
    linarith [hAS, hERM]
  have hmono : (∫ S, ((∫ z, F (A S) z ∂P) - ∫ z, F i₀ z ∂P) ∂μ) ≤
      ∫ S, (supOneSidedGap P F S +
        (((n : ℝ)⁻¹ * ∑ k, F i₀ (S k)) - ∫ z, F i₀ z ∂P)) ∂μ :=
    integral_mono hExcessInt (hGapInt.add hRestInt) hpoint
  rw [integral_add hGapInt hRestInt] at hmono
  have hrest0 : (∫ S, (((n : ℝ)⁻¹ * ∑ k, F i₀ (S k)) - ∫ z, F i₀ z ∂P) ∂μ) = 0 := by
    rw [integral_sub hEmp0 (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_empiricalMean_eq P hF hbound hn i₀, sub_self]
  rw [hrest0, add_zero] at hmono
  have hsym : (∫ S, supOneSidedGap P F S ∂μ) ≤ 2 * populationRademacher P F n :=
    integral_supOneSidedGap_le_two_mul_populationRademacher P hF hbound hsep hn
  linarith [hmono, hsym]

/-- Changing one coordinate changes a sign correlation by at most the value change. -/
private theorem abs_signCorr_update_sub {n : ℕ} (ε : Fin n → Bool) (v : Fin n → ℝ)
    (k : Fin n) (y : ℝ) :
    |signCorr ε (Function.update v k y) - signCorr ε v| ≤ |y - v k| := by
  have hdiff : signCorr ε (Function.update v k y) - signCorr ε v =
      MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype.rademacherSign ℝ ε k *
        (y - v k) := by
    simp only [signCorr]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [Finset.sum_eq_single k]
    · simp [Function.update_self]
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  rw [hdiff, abs_mul, abs_rademacherSign, one_mul]

/-- The uniform gap has bounded differences `(b - a) / n`. -/
private theorem abs_gap_update_le {Z ι : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P]
    {F : ι → Z → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) {n : ℕ} (S : Fin n → Z) (k : Fin n)
    (y : Z) :
    |supOneSidedGap P F (Function.update S k y) - supOneSidedGap P F S| ≤
      (b - a) / n := by
  have hdiff : ∀ i, (∑ j, F i (Function.update S k y j)) - ∑ j, F i (S j) =
      F i y - F i (S k) := by
    intro i
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  have hterm : ∀ i, |(((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ j, F i (Function.update S k y j)) -
      ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ j, F i (S j)))| ≤ (b - a) / n := by
    intro i
    have hsub : ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ j, F i (Function.update S k y j)) -
        ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ j, F i (S j)) =
        (n : ℝ)⁻¹ * (F i (S k) - F i y) := by
      have h := hdiff i
      have e1 : ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ j, F i (Function.update S k y j)) -
          ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ j, F i (S j)) =
          (n : ℝ)⁻¹ * ((∑ j, F i (S j)) - ∑ j, F i (Function.update S k y j)) := by
        ring
      rw [e1]
      have e2 : (∑ j, F i (S j)) - ∑ j, F i (Function.update S k y j) =
          F i (S k) - F i y := by
        linarith [h]
      rw [e2]
    have hbd : |F i (S k) - F i y| ≤ b - a := by
      have h1 := hbound i (S k)
      have h2 := hbound i y
      rw [Set.mem_Icc] at h1 h2
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * |F i (S k) - F i y| ≤ (n : ℝ)⁻¹ * (b - a) :=
          mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = (b - a) / n := by rw [div_eq_mul_inv, mul_comm]
  have hubB : ∀ (T : Fin n → Z), BddAbove (Set.range fun i =>
      ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ j, F i (T j))) := fun T =>
    bddAbove_range_of_le fun i => (le_abs_self _).trans (abs_gap_term_le P hF hbound T i)
  have hgap_eq : ∀ T : Fin n → Z, supOneSidedGap P F T =
      (⨆ i, ((∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ j, F i (T j))) := fun T => rfl
  rw [hgap_eq, hgap_eq]
  exact abs_iSup_sub_iSup_le (hubB _) (hubB _)
    (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)) hterm

/-- Empirical complexity has bounded differences `(b - a) / n`. -/
private theorem abs_rademacher_update_le {Z ι : Type*}
    {F : ι → Z → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) {n : ℕ} (S : Fin n → Z) (k : Fin n)
    (y : Z) :
    |rademacherComplexity (sampleValues (Set.range F) (Function.update S k y)) -
        rademacherComplexity (sampleValues (Set.range F) S)| ≤ (b - a) / n := by
  have hsign : ∀ ε : Fin n → Bool,
      |supCorr (sampleValues (Set.range F) (Function.update S k y)) ε -
        supCorr (sampleValues (Set.range F) S) ε| ≤ b - a := by
    intro ε
    rw [supCorr_sampleValues_eq, supCorr_sampleValues_eq]
    refine abs_iSup_sub_iSup_le
      (bddAbove_range_of_le (B := ↑n * (|a| + |b|)) fun i => ?_)
      (bddAbove_range_of_le (B := ↑n * (|a| + |b|)) fun i => ?_)
      (sub_nonneg.mpr hab) (fun i => ?_)
    · exact (le_abs_self _).trans (abs_signCorr_le ε _ fun j =>
        abs_le_of_mem_Icc (hbound i (Function.update S k y j)))
    · exact (le_abs_self _).trans (abs_signCorr_le ε _ fun j =>
        abs_le_of_mem_Icc (hbound i (S j)))
    · have hfun : (fun j => F i (Function.update S k y j)) =
          Function.update (fun j => F i (S j)) k (F i y) := by
        funext j
        by_cases hj : j = k
        · subst hj
          simp [Function.update_self]
        · simp [Function.update_of_ne hj]
      rw [hfun]
      refine (abs_signCorr_update_sub ε _ k _).trans ?_
      have h1 := hbound i y
      have h2 := hbound i (S k)
      rw [Set.mem_Icc] at h1 h2
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsumcard : (∑ _ε : Fin n → Bool, (b - a)) = (2 : ℝ) ^ n * (b - a) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    norm_cast
  have hsum : |(∑ ε, supCorr (sampleValues (Set.range F) (Function.update S k y)) ε) -
      (∑ ε, supCorr (sampleValues (Set.range F) S) ε)| ≤ (2 : ℝ) ^ n * (b - a) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun ε _ => hsign ε).trans ?_)
    exact le_of_eq hsumcard
  have hc : (0 : ℝ) ≤ (n : ℝ)⁻¹ * ((2 : ℝ) ^ n)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (by positivity)
  have hfac : (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
        ∑ ε, supCorr (sampleValues (Set.range F) (Function.update S k y)) ε) -
      (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ ε, supCorr (sampleValues (Set.range F) S) ε) =
      ((n : ℝ)⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
        ((∑ ε, supCorr (sampleValues (Set.range F) (Function.update S k y)) ε) -
          (∑ ε, supCorr (sampleValues (Set.range F) S) ε)) := by
    ring
  have h2ne : ((2 : ℝ) ^ n) ≠ 0 := ne_of_gt (by positivity)
  change |(n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
      ∑ ε, supCorr (sampleValues (Set.range F) (Function.update S k y)) ε) -
      (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ ε, supCorr (sampleValues (Set.range F) S) ε)| ≤
      (b - a) / n
  rw [hfac, abs_mul, abs_of_nonneg hc]
  calc ((n : ℝ)⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
        |(∑ ε, supCorr (sampleValues (Set.range F) (Function.update S k y)) ε) -
          (∑ ε, supCorr (sampleValues (Set.range F) S) ε)| ≤
        ((n : ℝ)⁻¹ * ((2 : ℝ) ^ n)⁻¹) * ((2 : ℝ) ^ n * (b - a)) :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = (b - a) / n := by
        have h2pow : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = 1 := inv_mul_cancel₀ h2ne
        calc ((n : ℝ)⁻¹ * ((2 : ℝ) ^ n)⁻¹) * ((2 : ℝ) ^ n * (b - a))
            = ((n : ℝ)⁻¹ * (b - a)) * (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n) := by ring
          _ = (n : ℝ)⁻¹ * (b - a) := by rw [h2pow, mul_one]
          _ = (b - a) / n := by rw [div_eq_mul_inv, mul_comm]

/-- A single empirical mean has bounded differences `(b - a) / n`. -/
private theorem abs_empMean_update_le {Z ι : Type*} {F : ι → Z → ℝ} {a b : ℝ}
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) {n : ℕ} (i₀ : ι)
    (S : Fin n → Z) (k : Fin n) (y : Z) :
    |(n : ℝ)⁻¹ * ∑ j, F i₀ (Function.update S k y j) -
        (n : ℝ)⁻¹ * ∑ j, F i₀ (S j)| ≤ (b - a) / n := by
  have hsum : (∑ j, F i₀ (Function.update S k y j)) - ∑ j, F i₀ (S j) =
      F i₀ y - F i₀ (S k) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  have hbd : |F i₀ y - F i₀ (S k)| ≤ b - a := by
    have h1 := hbound i₀ y
    have h2 := hbound i₀ (S k)
    rw [Set.mem_Icc] at h1 h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have heq : (n : ℝ)⁻¹ * ∑ j, F i₀ (Function.update S k y j) -
      (n : ℝ)⁻¹ * ∑ j, F i₀ (S j) = (n : ℝ)⁻¹ * (F i₀ y - F i₀ (S k)) := by
    rw [← mul_sub, hsum]
  rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * |F i₀ y - F i₀ (S k)| ≤ (n : ℝ)⁻¹ * (b - a) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = (b - a) / n := by rw [div_eq_mul_inv, mul_comm]

/-- The McDiarmid exponent at the Rademacher deviation scale. -/
private theorem exp_mcdiarmid_algebra {n : ℕ} (hn : 0 < n) {a b δ k : ℝ}
    (hab : a < b) (hδ : 0 < δ) (hk : 0 < k) :
    Real.exp (-2 * ((b - a) * √(log (k / δ) / (2 * n))) ^ 2 / ((b - a) ^ 2 / n)) ≤
      δ / k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hkδ : (0 : ℝ) < k / δ := div_pos hk hδ
  have hban : (b - a) ≠ 0 := hba.ne'
  have hnne : (n : ℝ) ≠ 0 := hnR.ne'
  by_cases hL0 : 0 ≤ log (k / δ) / (2 * n)
  · have hε2 : ((b - a) * √(log (k / δ) / (2 * n))) ^ 2 =
        (b - a) ^ 2 * (log (k / δ) / (2 * n)) := by
      rw [mul_pow, sq_sqrt hL0]
    have hexp : -2 * ((b - a) * √(log (k / δ) / (2 * n))) ^ 2 / ((b - a) ^ 2 / n) =
        -log (k / δ) := by
      rw [hε2]
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log hkδ, inv_div]
  · have hLt : log (k / δ) / (2 * n) < 0 := not_le.mp hL0
    have hsqrt : √(log (k / δ) / (2 * n)) = 0 := sqrt_eq_zero_of_nonpos hLt.le
    have h2nR : (0 : ℝ) < 2 * n := by positivity
    have hlogneg : log (k / δ) < 0 := by
      by_cases hcon : 0 ≤ log (k / δ)
      · exfalso
        have hnn : 0 ≤ log (k / δ) / (2 * n) := div_nonneg hcon h2nR.le
        linarith
      · exact not_le.mp hcon
    have hkδ1 : k / δ < 1 := (log_neg_iff hkδ).mp hlogneg
    have hδk1 : (1 : ℝ) < δ / k := by
      rw [one_lt_div hk]
      exact (div_lt_one hδ).mp hkδ1
    have hexp0 : -2 * ((b - a) * √(log (k / δ) / (2 * n))) ^ 2 / ((b - a) ^ 2 / n) =
        0 := by
      rw [hsqrt, mul_zero]
      simp
    rw [hexp0, Real.exp_zero]
    linarith [hδk1]

/-- McDiarmid upper tail at the Rademacher deviation scale. -/
private theorem mcdiarmid_upper_tail {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a < b)
    {f : (Fin n → Z) → ℝ} (hf : Measurable f)
    (hfc : ∀ x i y, |f (Function.update x i y) - f x| ≤ (b - a) / n)
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 < k) :
    (Measure.pi fun _ : Fin n => P).real
        {x | (b - a) * √(log (k / δ) / (2 * n)) ≤
          f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => P)} ≤ δ / k := by
  have hba0 : (0 : ℝ) ≤ b - a := sub_nonneg.mpr hab.le
  have hε : (0 : ℝ) ≤ (b - a) * √(log (k / δ) / (2 * n)) :=
    mul_nonneg hba0 (Real.sqrt_nonneg _)
  have hM := ProbabilityTheory.measureReal_sub_integral_ge_le_of_bounded_differences
    (μ := fun _ : Fin n => P) (f := f)
    (c := fun _ => ⟨(b - a) / n, div_nonneg hba0 (Nat.cast_nonneg n)⟩)
    hf hfc hε
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hM
  have hM2 : (Measure.pi fun _ : Fin n => P).real
      {x | (b - a) * √(log (k / δ) / (2 * n)) ≤
        f x - ∫ y, f y ∂(Measure.pi fun _ : Fin n => P)} ≤
      Real.exp (-2 * ((b - a) * √(log (k / δ) / (2 * n))) ^ 2 /
        ((n : ℝ) * ((b - a) / n) ^ 2)) := hM
  have hsum : (n : ℝ) * ((b - a) / n) ^ 2 = (b - a) ^ 2 / n := by
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [hsum] at hM2
  exact hM2.trans (exp_mcdiarmid_algebra hn hab hδ hk)

/-- McDiarmid lower tail at the Rademacher deviation scale. -/
private theorem mcdiarmid_lower_tail {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a < b)
    {f : (Fin n → Z) → ℝ} (hf : Measurable f)
    (hfc : ∀ x i y, |f (Function.update x i y) - f x| ≤ (b - a) / n)
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 < k) :
    (Measure.pi fun _ : Fin n => P).real
        {x | (b - a) * √(log (k / δ) / (2 * n)) ≤
          (∫ y, f y ∂(Measure.pi fun _ : Fin n => P)) - f x} ≤ δ / k := by
  have hba0 : (0 : ℝ) ≤ b - a := sub_nonneg.mpr hab.le
  have hε : (0 : ℝ) ≤ (b - a) * √(log (k / δ) / (2 * n)) :=
    mul_nonneg hba0 (Real.sqrt_nonneg _)
  have hM :=
    ProbabilityTheory.measureReal_integral_sub_ge_le_of_bounded_differences
      (μ := fun _ : Fin n => P) (f := f)
      (c := fun _ => ⟨(b - a) / n, div_nonneg hba0 (Nat.cast_nonneg n)⟩)
      hf hfc hε
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hM
  have hM2 : (Measure.pi fun _ : Fin n => P).real
      {x | (b - a) * √(log (k / δ) / (2 * n)) ≤
        (∫ y, f y ∂(Measure.pi fun _ : Fin n => P)) - f x} ≤
      Real.exp (-2 * ((b - a) * √(log (k / δ) / (2 * n))) ^ 2 /
        ((n : ℝ) * ((b - a) / n) ^ 2)) := hM
  have hsum : (n : ℝ) * ((b - a) / n) ^ 2 = (b - a) ^ 2 / n := by
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [hsum] at hM2
  exact hM2.trans (exp_mcdiarmid_algebra hn hab hδ hk)

/-- From an upper tail bound to a high-probability upper bound. -/
private theorem one_sub_le_of_upper_tail {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} {f : (Fin n → Z) → ℝ} (hf : Measurable f)
    {m ε d : ℝ}
    (h : (Measure.pi fun _ : Fin n => P).real {x | ε ≤ f x - m} ≤ d) :
    1 - d ≤ (Measure.pi fun _ : Fin n => P).real {x | f x ≤ m + ε} := by
  set μ := Measure.pi fun _ : Fin n => P
  have hmeas : MeasurableSet {x : Fin n → Z | ε ≤ f x - m} :=
    measurableSet_le measurable_const (hf.sub_const m)
  have hsub : {x : Fin n → Z | ε ≤ f x - m}ᶜ ⊆ {x | f x ≤ m + ε} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
    linarith
  calc 1 - d ≤ 1 - μ.real {x : Fin n → Z | ε ≤ f x - m} := by linarith [h]
    _ = μ.real {x : Fin n → Z | ε ≤ f x - m}ᶜ := by
        rw [measureReal_compl hmeas, probReal_univ]
    _ ≤ μ.real {x | f x ≤ m + ε} := measureReal_mono hsub

/-- From a lower tail bound to a high-probability upper bound on the mean. -/
private theorem one_sub_le_of_lower_tail {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} {f : (Fin n → Z) → ℝ} (hf : Measurable f)
    {m ε d : ℝ}
    (h : (Measure.pi fun _ : Fin n => P).real {x | ε ≤ m - f x} ≤ d) :
    1 - d ≤ (Measure.pi fun _ : Fin n => P).real {x | m ≤ f x + ε} := by
  set μ := Measure.pi fun _ : Fin n => P
  have hmeas : MeasurableSet {x : Fin n → Z | ε ≤ m - f x} :=
    measurableSet_le measurable_const (measurable_const.sub hf)
  have hsub : {x : Fin n → Z | ε ≤ m - f x}ᶜ ⊆ {x | m ≤ f x + ε} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
    linarith
  calc 1 - d ≤ 1 - μ.real {x : Fin n → Z | ε ≤ m - f x} := by linarith [h]
    _ = μ.real {x : Fin n → Z | ε ≤ m - f x}ᶜ := by
        rw [measureReal_compl hmeas, probReal_univ]
    _ ≤ μ.real {x | m ≤ f x + ε} := measureReal_mono hsub

/-- Two high-probability events intersect to a high-probability event. -/
private theorem one_sub_add_le_inter {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {n : ℕ} {A B : Set (Fin n → Z)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {d1 d2 : ℝ}
    (h1 : 1 - d1 ≤ (Measure.pi fun _ : Fin n => P).real A)
    (h2 : 1 - d2 ≤ (Measure.pi fun _ : Fin n => P).real B) :
    1 - (d1 + d2) ≤ (Measure.pi fun _ : Fin n => P).real (A ∩ B) := by
  set μ := Measure.pi fun _ : Fin n => P
  have hcompl : MeasurableSet (Aᶜ ∪ Bᶜ) := hA.compl.union hB.compl
  have hAc : μ.real Aᶜ ≤ d1 := by
    rw [measureReal_compl hA, probReal_univ]
    linarith [h1]
  have hBc : μ.real Bᶜ ≤ d2 := by
    rw [measureReal_compl hB, probReal_univ]
    linarith [h2]
  have hunion : μ.real (Aᶜ ∪ Bᶜ) ≤ d1 + d2 :=
    (measureReal_union_le _ _).trans (add_le_add hAc hBc)
  have hinter : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by simp
  rw [hinter, measureReal_compl hcompl, probReal_univ]
  linarith [hunion]

/-- Interval endpoints are ordered when the index type is inhabited. -/
private theorem le_of_mem_Icc_of_nonempty {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ}
    (hbound : ∀ i z, F i z ∈ Set.Icc a b) [Nonempty ι] : a ≤ b := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨z₀⟩ := P.nonempty_of_neZero
  have h := hbound i₀ z₀
  rw [Set.mem_Icc] at h
  exact h.1.trans h.2

/-- Sample complexity vanishes for a constant class. -/
private theorem rademacherComplexity_sampleValues_eq_zero_of_const {Z ι : Type*}
    {F : ι → Z → ℝ} {n : ℕ} {c : ℝ} (hF : ∀ i z, F i z = c)
    (S : Fin n → Z) :
    rademacherComplexity (sampleValues (Set.range F) S) = 0 := by
  rcases Set.eq_empty_or_nonempty (Set.range F) with h0 | hne
  · have hS : sampleValues (Set.range F) S = ∅ := by
      unfold sampleValues
      rw [h0, Set.image_empty]
    rw [hS]
    exact rademacherComplexity_empty
  · obtain ⟨f, hf⟩ := hne
    obtain ⟨i₀, rfl⟩ := hf
    have hS : sampleValues (Set.range F) S = {(fun _ : Fin n => c)} := by
      ext v
      simp only [sampleValues, Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, ⟨i, rfl⟩, rfl⟩
        funext k
        exact hF i (S k)
      · intro hv
        refine ⟨F i₀, ⟨i₀, rfl⟩, ?_⟩
        rw [hv]
        funext k
        exact hF i₀ (S k)
    rw [hS]
    exact rademacherComplexity_singleton _

/-- Population complexity vanishes for a constant class. -/
private theorem populationRademacher_eq_zero_of_const {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) {F : ι → Z → ℝ} {n : ℕ} {c : ℝ} (hF : ∀ i z, F i z = c) :
    populationRademacher P F n = 0 :=
  populationRademacher_eq_zero_of_forall P fun S =>
    rademacherComplexity_sampleValues_eq_zero_of_const hF S

/-- The one-sided gap of the negated losses is the uniform deviation of the empirical risks above
the expected risks. -/
private theorem supOneSidedGap_neg_eq {Z ι : Type*} [MeasurableSpace Z] (P : Measure Z)
    (F : ι → Z → ℝ) {n : ℕ} (S : Fin n → Z) :
    supOneSidedGap P (fun i z => -F i z) S =
      ⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (S k) - ∫ z, F i z ∂P) := by
  unfold supOneSidedGap
  congr 1
  funext i
  rw [integral_neg, Finset.sum_neg_distrib, mul_neg]
  ring

/-- **Concentration of the uniform deviation.** Let `z₁, …, zₙ`, with `n ≥ 1`, be independent and
identically distributed with law `P`, a probability measure on `Z`, and let `(F i)_{i ∈ ι}` be
measurable functions on `Z` with values in `[0, L]`, `L > 0`: the losses `z = (x, y) ↦ ℓ(y, f(x))`
of the predictors `f` of a class, with expected risks `R(i) = ∫ F i dP` and empirical risks
`R̂(i) = (1/n) ∑ₖ F i (zₖ)`. If the uniform deviation `H = sup_i (R(i) - R̂(i))`, read as `0` for
an empty class, is a measurable function of the sample, then for every `δ ∈ (0, 1]`, with
probability at least `1 - δ`, `H ≤ E[H] + L √(log (1 / δ) / (2 n))`.

Source's version: Bach writes this bound with probability greater than `1 - δ`, for
`δ ∈ (0, 1)` and a loss with values in `[0, ℓ∞]` on the support of the data.

Source: F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 4.4.1, p. 87
of the author's PDF dated 26 May 2025 (the version read), applying McDiarmid's inequality
(Section 1.2.2, Proposition 1.3, p. 13). Derived here: the bound with probability at least
`1 - δ`, for every `δ ∈ (0, 1]`. -/
theorem supOneSidedGap_le_integral_add_highProb {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {L : ℝ} (hL : 0 < L)
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc 0 L) {n : ℕ} (hn : 0 < n)
    (hmeas : Measurable (supOneSidedGap P F (n := n))) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n => P).real
      {S | supOneSidedGap P F S ≤
        (∫ S', supOneSidedGap P F S' ∂(Measure.pi fun _ : Fin n => P)) +
          L * √(log (1 / δ) / (2 * n))} := by
  have htail := mcdiarmid_upper_tail P hn hL hmeas
    (fun x i y => abs_gap_update_le P hL.le hF hbound x i y) hδ.1 one_pos
  simp only [sub_zero, div_one] at htail
  exact one_sub_le_of_upper_tail P hmeas htail

/-- **Concentration of both uniform deviations.** Let `z₁, …, zₙ`, with `n ≥ 1`, be independent
and identically distributed with law `P`, a probability measure on `Z`, and let `(F i)_{i ∈ ι}` be
measurable functions on `Z` with values in `[0, L]`, `L > 0`: the losses of the predictors of a
class, with expected risks `R(i) = ∫ F i dP` and empirical risks `R̂(i) = (1/n) ∑ₖ F i (zₖ)`. If
the uniform deviations `H = sup_i (R(i) - R̂(i))` and `H' = sup_i (R̂(i) - R(i))`, both read as `0`
for an empty class, are measurable functions of the sample, then for every `δ ∈ (0, 1]`, with
probability at least `1 - δ`, both `H ≤ E[H] + L √(log (2 / δ) / (2 n))` and
`H' ≤ E[H'] + L √(log (2 / δ) / (2 n))`.

Source's version: Bach writes this bound with probability greater than `1 - δ`, for
`δ ∈ (0, 1)` and a loss with values in `[0, ℓ∞]` on the support of the data.

Source: F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 4.4.1, p. 87
and its footnote 7 (the union bound over the two deviations), of the author's PDF dated
26 May 2025 (the version read). Derived here: the bound with probability at least `1 - δ`, for
every `δ ∈ (0, 1]`. -/
theorem supOneSidedGap_two_sided_highProb {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {L : ℝ} (hL : 0 < L)
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc 0 L) {n : ℕ} (hn : 0 < n)
    (hmeas : Measurable (supOneSidedGap P F (n := n)))
    (hmeas' : Measurable fun S : Fin n → Z =>
      ⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (S k) - ∫ z, F i z ∂P))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n => P).real
      {S | supOneSidedGap P F S ≤
          (∫ S', supOneSidedGap P F S' ∂(Measure.pi fun _ : Fin n => P)) +
            L * √(log (2 / δ) / (2 * n)) ∧
        (⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (S k) - ∫ z, F i z ∂P)) ≤
          (∫ S', (⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (S' k) - ∫ z, F i z ∂P))
            ∂(Measure.pi fun _ : Fin n => P)) + L * √(log (2 / δ) / (2 * n))} := by
  set μ := Measure.pi fun _ : Fin n => P
  have hneg : (fun S : Fin n → Z => ⨆ i, ((n : ℝ)⁻¹ * ∑ k, F i (S k) - ∫ z, F i z ∂P)) =
      supOneSidedGap P (fun i z => -F i z) (n := n) :=
    funext fun S => (supOneSidedGap_neg_eq P F S).symm
  have hmeasN : Measurable (supOneSidedGap P (fun i z => -F i z) (n := n)) := hneg ▸ hmeas'
  have hboundN : ∀ i z, -F i z ∈ Set.Icc (-L) 0 := fun i z => by
    have h := hbound i z
    rw [Set.mem_Icc] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have hFN : ∀ i, Measurable fun z => -F i z := fun i => (hF i).neg
  have ht1 := mcdiarmid_upper_tail P hn hL hmeas
    (fun x i y => abs_gap_update_le P hL.le hF hbound x i y) hδ.1 two_pos
  have ht2 := mcdiarmid_upper_tail P hn (neg_lt_zero.mpr hL) hmeasN
    (fun x i y => abs_gap_update_le P (neg_nonpos.mpr hL.le) hFN hboundN x i y) hδ.1 two_pos
  simp only [sub_zero, sub_neg_eq_add, zero_add] at ht1 ht2
  have h1 := one_sub_le_of_upper_tail P hmeas ht1
  have h2 := one_sub_le_of_upper_tail P hmeasN ht2
  have hA : MeasurableSet {S : Fin n → Z | supOneSidedGap P F S ≤
      (∫ S', supOneSidedGap P F S' ∂μ) + L * √(log (2 / δ) / (2 * n))} :=
    measurableSet_le hmeas measurable_const
  have hB : MeasurableSet {S : Fin n → Z | supOneSidedGap P (fun i z => -F i z) S ≤
      (∫ S', supOneSidedGap P (fun i z => -F i z) S' ∂μ) + L * √(log (2 / δ) / (2 * n))} :=
    measurableSet_le hmeasN measurable_const
  have h := one_sub_add_le_inter P hA hB h1 h2
  rw [add_halves] at h
  simp only [supOneSidedGap_neg_eq] at h
  exact h

/-- **Concentration of empirical Rademacher complexity**: with probability at least `1 - δ`, the
population Rademacher complexity is at most the empirical Rademacher complexity plus
`(b - a) √(log (1 / δ) / (2 n))`. It assumes a probability measure, measurability of every `F i`,
the interval bound, pointwise separability, the endpoint order and a positive confidence
parameter. -/
theorem populationRademacher_le_empirical_add_highProb {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hsep : PointwiseSeparable F) {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n => P).real
      {S | populationRademacher P F n ≤
        rademacherComplexity (sampleValues (Set.range F) S) +
          (b - a) * √(log (1 / δ) / (2 * n))} := by
  set μ := Measure.pi fun _ : Fin n => P
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hR0 : ∀ S : Fin 0 → Z,
        rademacherComplexity (sampleValues (Set.range F) S) = 0 := fun S => by
      unfold rademacherComplexity
      rw [Nat.cast_zero, inv_zero, zero_mul]
    have hRn0 : populationRademacher P F 0 = 0 :=
      populationRademacher_eq_zero_of_forall P hR0
    have hev : {S : Fin 0 → Z | populationRademacher P F 0 ≤
        rademacherComplexity (sampleValues (Set.range F) S) +
          (b - a) * √(log (1 / δ) / (2 * (0 : ℕ)))} = Set.univ :=
      Set.eq_univ_of_forall fun S => by
        change populationRademacher P F 0 ≤ _
        rw [hRn0, hR0 S]
        simp
    rw [hev, probReal_univ]
    linarith [hδ]
  · rcases eq_or_lt_of_le hab with habeq | hablt
    · have hFconst : ∀ i z, F i z = a := fun i z => by
        have h := hbound i z
        rw [← habeq] at h
        exact le_antisymm h.2 h.1
      have hR0 : ∀ S : Fin n → Z,
          rademacherComplexity (sampleValues (Set.range F) S) = 0 :=
        fun S => rademacherComplexity_sampleValues_eq_zero_of_const hFconst S
      have hRn0 : populationRademacher P F n = 0 :=
        populationRademacher_eq_zero_of_const P hFconst
      have hba0 : b - a = 0 := by rw [habeq, sub_self]
      have hev : {S : Fin n → Z | populationRademacher P F n ≤
          rademacherComplexity (sampleValues (Set.range F) S) +
            (b - a) * √(log (1 / δ) / (2 * n))} = Set.univ :=
        Set.eq_univ_of_forall fun S => by
          change populationRademacher P F n ≤ _
          rw [hRn0, hR0 S, hba0, zero_mul, add_zero]
      rw [hev, probReal_univ]
      linarith [hδ]
    · have hRMeas : Measurable (fun S : Fin n → Z =>
          rademacherComplexity (sampleValues (Set.range F) S)) :=
        measurable_rademacherComplexity_sampleValues_of_pointwiseSeparable hF hbound
          hsep
      have htail := mcdiarmid_lower_tail P hn hablt hRMeas
        (fun x i y => abs_rademacher_update_le hablt.le hbound x i y) hδ one_pos
      rw [div_one] at htail
      exact one_sub_le_of_lower_tail P hRMeas htail

/-- **Population Rademacher generalization bound** (Mohri, Rostamizadeh and Talwalkar,
Theorem 3.3(1); sharp form of Shalev-Shwartz and Ben-David, Theorem 26.5(1)): with probability at
least `1 - δ`, every `i : ι` satisfies
`𝔼_P[F i] ≤ (1/n) ∑ₖ F i (S k) + 2 R_n(F) + (b - a) √(log (1 / δ) / (2 n))`. It assumes a
probability measure, measurability of every `F i`, the interval bound, pointwise separability,
positive sample size and a positive confidence parameter. -/
theorem rademacher_generalization_population_highProb {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hsep : PointwiseSeparable F) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n => P).real
      {S | ∀ i : ι, ∫ z, F i z ∂P ≤
        (n : ℝ)⁻¹ * ∑ k, F i (S k) + 2 * populationRademacher P F n +
          (b - a) * √(log (1 / δ) / (2 * n))} := by
  set μ := Measure.pi fun _ : Fin n => P
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hι
    have hev : {S : Fin n → Z | ∀ i : ι, ∫ z, F i z ∂P ≤
        (n : ℝ)⁻¹ * ∑ k, F i (S k) + 2 * populationRademacher P F n +
          (b - a) * √(log (1 / δ) / (2 * n))} = Set.univ :=
      Set.eq_univ_of_forall fun S i => False.elim (IsEmpty.false i)
    rw [hev, probReal_univ]
    linarith [hδ]
  · have := hι
    have hab : a ≤ b := le_of_mem_Icc_of_nonempty P hbound
    rcases eq_or_lt_of_le hab with habeq | hablt
    · have hFconst : ∀ i z, F i z = a := fun i z => by
        have h := hbound i z
        rw [← habeq] at h
        exact le_antisymm h.2 h.1
      have hE : ∀ i, (∫ z, F i z ∂P) = a := fun i => by
        have hfun : (fun z => F i z) = fun _ => a := funext fun z => hFconst i z
        rw [hfun, integral_const, probReal_univ, one_smul]
      have hemp : ∀ (S : Fin n → Z) i, (n : ℝ)⁻¹ * ∑ k, F i (S k) = a := fun S i => by
        simp_rw [hFconst i]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc]
        have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [inv_mul_cancel₀ hnne, one_mul]
      have hRn0 : populationRademacher P F n = 0 :=
        populationRademacher_eq_zero_of_const P hFconst
      have hba0 : b - a = 0 := by rw [habeq, sub_self]
      have hev : {S : Fin n → Z | ∀ i : ι, ∫ z, F i z ∂P ≤
          (n : ℝ)⁻¹ * ∑ k, F i (S k) + 2 * populationRademacher P F n +
            (b - a) * √(log (1 / δ) / (2 * n))} = Set.univ :=
        Set.eq_univ_of_forall fun S i => by
          show (∫ z, F i z ∂P) ≤ _
          rw [hE i, hemp S i, hRn0, hba0]
          simp only [mul_zero, zero_mul, add_zero, le_refl]
      rw [hev, probReal_univ]
      linarith [hδ]
    · have hGapMeas : Measurable (supOneSidedGap P F (n := n)) :=
        measurable_supOneSidedGap_of_pointwiseSeparable P hF hbound hsep
      have htail := mcdiarmid_upper_tail P hn hablt hGapMeas
        (fun x i y => abs_gap_update_le P hablt.le hF hbound x i y) hδ one_pos
      rw [div_one] at htail
      have hconc := one_sub_le_of_upper_tail P hGapMeas htail
      refine hconc.trans (measureReal_mono fun S hS i => ?_)
      simp only [Set.mem_ofPred_eq] at hS ⊢
      have hle : (∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k, F i (S k) ≤
          supOneSidedGap P F S :=
        le_supOneSidedGap P hF hbound S i
      have hsym : (∫ S, supOneSidedGap P F S ∂μ) ≤
          2 * populationRademacher P F n :=
        integral_supOneSidedGap_le_two_mul_populationRademacher P hF hbound hsep hn
      linarith [hS, hle, hsym]

/-- **Empirical (data-dependent) Rademacher generalization bound** (Mohri, Rostamizadeh and
Talwalkar, Theorem 3.3(2); sharp form of Shalev-Shwartz and Ben-David, Theorem 26.5(2)): with
probability at least `1 - δ`, every `i : ι` satisfies
`𝔼_P[F i] ≤ (1/n) ∑ₖ F i (S k) + 2 R(F ∘ S) + 3 (b - a) √(log (2 / δ) / (2 n))`. It assumes a
probability measure, measurability of every `F i`, the interval bound, pointwise separability,
positive sample size and a positive confidence parameter. -/
theorem rademacher_generalization_empirical_highProb {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hsep : PointwiseSeparable F) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n => P).real
      {S | ∀ i : ι, ∫ z, F i z ∂P ≤
        (n : ℝ)⁻¹ * ∑ k, F i (S k) +
          2 * rademacherComplexity (sampleValues (Set.range F) S) +
          3 * (b - a) * √(log (2 / δ) / (2 * n))} := by
  set μ := Measure.pi fun _ : Fin n => P
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hι
    have hev : {S : Fin n → Z | ∀ i : ι, ∫ z, F i z ∂P ≤
        (n : ℝ)⁻¹ * ∑ k, F i (S k) +
          2 * rademacherComplexity (sampleValues (Set.range F) S) +
          3 * (b - a) * √(log (2 / δ) / (2 * n))} = Set.univ :=
      Set.eq_univ_of_forall fun S i => False.elim (IsEmpty.false i)
    rw [hev, probReal_univ]
    linarith [hδ]
  · have := hι
    have hab : a ≤ b := le_of_mem_Icc_of_nonempty P hbound
    rcases eq_or_lt_of_le hab with habeq | hablt
    · have hFconst : ∀ i z, F i z = a := fun i z => by
        have h := hbound i z
        rw [← habeq] at h
        exact le_antisymm h.2 h.1
      have hE : ∀ i, (∫ z, F i z ∂P) = a := fun i => by
        have hfun : (fun z => F i z) = fun _ => a := funext fun z => hFconst i z
        rw [hfun, integral_const, probReal_univ, one_smul]
      have hemp : ∀ (S : Fin n → Z) i, (n : ℝ)⁻¹ * ∑ k, F i (S k) = a := fun S i => by
        simp_rw [hFconst i]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc]
        have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [inv_mul_cancel₀ hnne, one_mul]
      have hR0 : ∀ S : Fin n → Z,
          rademacherComplexity (sampleValues (Set.range F) S) = 0 :=
        fun S => rademacherComplexity_sampleValues_eq_zero_of_const hFconst S
      have hba0 : b - a = 0 := by rw [habeq, sub_self]
      have hev : {S : Fin n → Z | ∀ i : ι, ∫ z, F i z ∂P ≤
          (n : ℝ)⁻¹ * ∑ k, F i (S k) +
            2 * rademacherComplexity (sampleValues (Set.range F) S) +
            3 * (b - a) * √(log (2 / δ) / (2 * n))} = Set.univ :=
        Set.eq_univ_of_forall fun S i => by
          show (∫ z, F i z ∂P) ≤ _
          rw [hE i, hemp S i, hR0 S, hba0]
          simp only [mul_zero, zero_mul, add_zero, le_refl]
      rw [hev, probReal_univ]
      linarith [hδ]
    · have hδ2 : (0 : ℝ) < δ / 2 := by linarith [hδ]
      have hGapMeas : Measurable (supOneSidedGap P F (n := n)) :=
        measurable_supOneSidedGap_of_pointwiseSeparable P hF hbound hsep
      have hRMeas : Measurable (fun S : Fin n → Z =>
          rademacherComplexity (sampleValues (Set.range F) S)) :=
        measurable_rademacherComplexity_sampleValues_of_pointwiseSeparable hF hbound
          hsep
      have hA1 : 1 - δ / 2 ≤ μ.real {S : Fin n → Z | supOneSidedGap P F S ≤
          (∫ S', supOneSidedGap P F S' ∂μ) +
            (b - a) * √(log (2 / δ) / (2 * n))} := by
        have htail := mcdiarmid_upper_tail P hn hablt hGapMeas
          (fun x i y => abs_gap_update_le P hablt.le hF hbound x i y) hδ
          (show (0 : ℝ) < 2 by norm_num)
        exact one_sub_le_of_upper_tail P hGapMeas htail
      have hA2 : 1 - δ / 2 ≤ μ.real {S : Fin n → Z | populationRademacher P F n ≤
          rademacherComplexity (sampleValues (Set.range F) S) +
            (b - a) * √(log (2 / δ) / (2 * n))} := by
        have h5 := populationRademacher_le_empirical_add_highProb (n := n) P hab hF
          hbound hsep (δ := δ / 2) hδ2
        have hlog : (1 : ℝ) / (δ / 2) = 2 / δ := one_div_div _ _
        rw [hlog] at h5
        exact h5
      have hA1meas : MeasurableSet {S : Fin n → Z | supOneSidedGap P F S ≤
          (∫ S', supOneSidedGap P F S' ∂μ) +
            (b - a) * √(log (2 / δ) / (2 * n))} :=
        measurableSet_le hGapMeas measurable_const
      have hA2meas : MeasurableSet {S : Fin n → Z | populationRademacher P F n ≤
          rademacherComplexity (sampleValues (Set.range F) S) +
            (b - a) * √(log (2 / δ) / (2 * n))} :=
        measurableSet_le measurable_const (hRMeas.add_const _)
      have hI : 1 - (δ / 2 + δ / 2) ≤ μ.real
          ({S : Fin n → Z | supOneSidedGap P F S ≤
            (∫ S', supOneSidedGap P F S' ∂μ) +
              (b - a) * √(log (2 / δ) / (2 * n))} ∩
            {S : Fin n → Z | populationRademacher P F n ≤
            rademacherComplexity (sampleValues (Set.range F) S) +
              (b - a) * √(log (2 / δ) / (2 * n))}) :=
        one_sub_add_le_inter P hA1meas hA2meas hA1 hA2
      have hδeq : δ / 2 + δ / 2 = δ := by ring
      rw [hδeq] at hI
      have hsym : (∫ S, supOneSidedGap P F S ∂μ) ≤
          2 * populationRademacher P F n :=
        integral_supOneSidedGap_le_two_mul_populationRademacher P hF hbound hsep hn
      refine hI.trans (measureReal_mono fun S hS i => ?_)
      obtain ⟨hS1, hS2⟩ := hS
      simp only [Set.mem_ofPred_eq] at hS1 hS2 ⊢
      have hle : (∫ z, F i z ∂P) - (n : ℝ)⁻¹ * ∑ k, F i (S k) ≤
          supOneSidedGap P F S :=
        le_supOneSidedGap P hF hbound S i
      linarith [hS1, hS2, hle, hsym]

/-- **Data-dependent ERM excess-risk bound** (sharp form of Shalev-Shwartz and Ben-David,
Theorem 26.5(3)): for any fixed comparator `i₀ : ι`, the real-valued outer measure `.real` of the
bad sample set, where some empirical risk minimizer `ĥ` on `S` violates
`𝔼_P[F ĥ] - 𝔼_P[F i₀] ≤ 2 R(F ∘ S) + 4 (b - a) √(log (3 / δ) / (2 n))`, is at most `δ`. The bad
set need not be measurable. It assumes a probability measure, measurability of every `F i`, the
interval bound, pointwise separability, positive sample size, a positive confidence parameter and a
fixed comparator. -/
theorem rademacher_erm_excessRisk_empirical_highProb {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {a b : ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc a b)
    (hsep : PointwiseSeparable F) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (i₀ : ι) :
    (Measure.pi fun _ : Fin n => P).real
      {S | ∃ ĥ : ι, (∀ j, (n : ℝ)⁻¹ * ∑ k, F ĥ (S k) ≤ (n : ℝ)⁻¹ * ∑ k, F j (S k)) ∧
        2 * rademacherComplexity (sampleValues (Set.range F) S) +
          4 * (b - a) * √(log (3 / δ) / (2 * n)) <
          (∫ z, F ĥ z ∂P) - (∫ z, F i₀ z ∂P)} ≤ δ := by
  set μ := Measure.pi fun _ : Fin n => P
  have hι : Nonempty ι := ⟨i₀⟩
  have hab : a ≤ b := le_of_mem_Icc_of_nonempty P hbound
  rcases eq_or_lt_of_le hab with habeq | hablt
  · have hFconst : ∀ i z, F i z = a := fun i z => by
      have h := hbound i z
      rw [← habeq] at h
      exact le_antisymm h.2 h.1
    have hE : ∀ i, (∫ z, F i z ∂P) = a := fun i => by
      have hfun : (fun z => F i z) = fun _ => a := funext fun z => hFconst i z
      rw [hfun, integral_const, probReal_univ, one_smul]
    have hR0 : ∀ S : Fin n → Z,
        rademacherComplexity (sampleValues (Set.range F) S) = 0 :=
      fun S => rademacherComplexity_sampleValues_eq_zero_of_const hFconst S
    have hba0 : b - a = 0 := by rw [habeq, sub_self]
    have hev : {S : Fin n → Z | ∃ ĥ : ι,
        (∀ j, (n : ℝ)⁻¹ * ∑ k, F ĥ (S k) ≤ (n : ℝ)⁻¹ * ∑ k, F j (S k)) ∧
          2 * rademacherComplexity (sampleValues (Set.range F) S) +
            4 * (b - a) * √(log (3 / δ) / (2 * n)) <
            (∫ z, F ĥ z ∂P) - (∫ z, F i₀ z ∂P)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro S hS
      simp only [Set.mem_ofPred_eq] at hS
      obtain ⟨ĥ, -, hlt⟩ := hS
      rw [hE ĥ, hE i₀, hR0 S, hba0] at hlt
      simp only [sub_self, mul_zero, zero_mul, add_zero, lt_self_iff_false] at hlt
    rw [hev, measureReal_empty]
    linarith [hδ]
  · have hδ3 : (0 : ℝ) < δ / 3 := by linarith [hδ]
    have hGapMeas : Measurable (supOneSidedGap P F (n := n)) :=
      measurable_supOneSidedGap_of_pointwiseSeparable P hF hbound hsep
    have hRMeas : Measurable (fun S : Fin n → Z =>
        rademacherComplexity (sampleValues (Set.range F) S)) :=
      measurable_rademacherComplexity_sampleValues_of_pointwiseSeparable hF hbound
        hsep
    have hEmpMeas : Measurable (fun S : Fin n → Z =>
        (n : ℝ)⁻¹ * ∑ k, F i₀ (S k)) :=
      Measurable.const_mul
        (Finset.measurable_sum _ fun k _ => (hF i₀).comp (measurable_pi_apply k)) _
    have hA1 : 1 - δ / 3 ≤ μ.real {S : Fin n → Z | supOneSidedGap P F S ≤
        (∫ S', supOneSidedGap P F S' ∂μ) +
          (b - a) * √(log (3 / δ) / (2 * n))} := by
      have htail := mcdiarmid_upper_tail P hn hablt hGapMeas
        (fun x i y => abs_gap_update_le P hablt.le hF hbound x i y) hδ
        (show (0 : ℝ) < 3 by norm_num)
      exact one_sub_le_of_upper_tail P hGapMeas htail
    have hA2 : 1 - δ / 3 ≤ μ.real {S : Fin n → Z | populationRademacher P F n ≤
        rademacherComplexity (sampleValues (Set.range F) S) +
          (b - a) * √(log (3 / δ) / (2 * n))} := by
      have h5 := populationRademacher_le_empirical_add_highProb (n := n) P hab hF
        hbound hsep (δ := δ / 3) hδ3
      have hlog : (1 : ℝ) / (δ / 3) = 3 / δ := one_div_div _ _
      rw [hlog] at h5
      exact h5
    have hA3 : 1 - δ / 3 ≤ μ.real {S : Fin n → Z |
        (n : ℝ)⁻¹ * ∑ k, F i₀ (S k) ≤ (∫ z, F i₀ z ∂P) +
          (b - a) * √(log (3 / δ) / (2 * n))} := by
      have htail := mcdiarmid_upper_tail P hn hablt hEmpMeas
        (fun x i y => abs_empMean_update_le hbound i₀ x i y) hδ
        (show (0 : ℝ) < 3 by norm_num)
      have hconc := one_sub_le_of_upper_tail P hEmpMeas htail
      rw [integral_empiricalMean_eq P hF hbound hn i₀] at hconc
      exact hconc
    have hA1meas : MeasurableSet {S : Fin n → Z | supOneSidedGap P F S ≤
        (∫ S', supOneSidedGap P F S' ∂μ) +
          (b - a) * √(log (3 / δ) / (2 * n))} :=
      measurableSet_le hGapMeas measurable_const
    have hA2meas : MeasurableSet {S : Fin n → Z | populationRademacher P F n ≤
        rademacherComplexity (sampleValues (Set.range F) S) +
          (b - a) * √(log (3 / δ) / (2 * n))} :=
      measurableSet_le measurable_const (hRMeas.add_const _)
    have hA3meas : MeasurableSet {S : Fin n → Z |
        (n : ℝ)⁻¹ * ∑ k, F i₀ (S k) ≤ (∫ z, F i₀ z ∂P) +
          (b - a) * √(log (3 / δ) / (2 * n))} :=
      measurableSet_le hEmpMeas measurable_const
    have hI12 : 1 - (δ / 3 + δ / 3) ≤ μ.real
        ({S : Fin n → Z | supOneSidedGap P F S ≤
          (∫ S', supOneSidedGap P F S' ∂μ) +
            (b - a) * √(log (3 / δ) / (2 * n))} ∩
          {S : Fin n → Z | populationRademacher P F n ≤
          rademacherComplexity (sampleValues (Set.range F) S) +
            (b - a) * √(log (3 / δ) / (2 * n))}) :=
      one_sub_add_le_inter P hA1meas hA2meas hA1 hA2
    have hI : 1 - ((δ / 3 + δ / 3) + δ / 3) ≤ μ.real
        (({S : Fin n → Z | supOneSidedGap P F S ≤
          (∫ S', supOneSidedGap P F S' ∂μ) +
            (b - a) * √(log (3 / δ) / (2 * n))} ∩
          {S : Fin n → Z | populationRademacher P F n ≤
          rademacherComplexity (sampleValues (Set.range F) S) +
            (b - a) * √(log (3 / δ) / (2 * n))}) ∩
          {S : Fin n → Z | (n : ℝ)⁻¹ * ∑ k, F i₀ (S k) ≤
          (∫ z, F i₀ z ∂P) + (b - a) * √(log (3 / δ) / (2 * n))}) :=
      one_sub_add_le_inter P (hA1meas.inter hA2meas) hA3meas hI12 hA3
    have hδeq : (δ / 3 + δ / 3) + δ / 3 = δ := by ring
    rw [hδeq] at hI
    have hsym : (∫ S, supOneSidedGap P F S ∂μ) ≤
        2 * populationRademacher P F n :=
      integral_supOneSidedGap_le_two_mul_populationRademacher P hF hbound hsep hn
    have hGmeas : MeasurableSet
        (({S : Fin n → Z | supOneSidedGap P F S ≤
          (∫ S', supOneSidedGap P F S' ∂μ) +
            (b - a) * √(log (3 / δ) / (2 * n))} ∩
          {S : Fin n → Z | populationRademacher P F n ≤
          rademacherComplexity (sampleValues (Set.range F) S) +
            (b - a) * √(log (3 / δ) / (2 * n))}) ∩
          {S : Fin n → Z | (n : ℝ)⁻¹ * ∑ k, F i₀ (S k) ≤
          (∫ z, F i₀ z ∂P) + (b - a) * √(log (3 / δ) / (2 * n))}) :=
      (hA1meas.inter hA2meas).inter hA3meas
    have hsub : {S : Fin n → Z | ∃ ĥ : ι,
        (∀ j, (n : ℝ)⁻¹ * ∑ k, F ĥ (S k) ≤ (n : ℝ)⁻¹ * ∑ k, F j (S k)) ∧
          2 * rademacherComplexity (sampleValues (Set.range F) S) +
            4 * (b - a) * √(log (3 / δ) / (2 * n)) <
            (∫ z, F ĥ z ∂P) - (∫ z, F i₀ z ∂P)} ⊆
        (({S : Fin n → Z | supOneSidedGap P F S ≤
          (∫ S', supOneSidedGap P F S' ∂μ) +
            (b - a) * √(log (3 / δ) / (2 * n))} ∩
          {S : Fin n → Z | populationRademacher P F n ≤
          rademacherComplexity (sampleValues (Set.range F) S) +
            (b - a) * √(log (3 / δ) / (2 * n))}) ∩
          {S : Fin n → Z | (n : ℝ)⁻¹ * ∑ k, F i₀ (S k) ≤
          (∫ z, F i₀ z ∂P) + (b - a) * √(log (3 / δ) / (2 * n))})ᶜ := by
      intro S hS hG
      simp only [Set.mem_ofPred_eq] at hS
      obtain ⟨ĥ, hERM, hlt⟩ := hS
      obtain ⟨⟨hS1, hS2⟩, hS3⟩ := hG
      simp only [Set.mem_ofPred_eq] at hS1 hS2 hS3
      have hle : (∫ z, F ĥ z ∂P) - (n : ℝ)⁻¹ * ∑ k, F ĥ (S k) ≤
          supOneSidedGap P F S :=
        le_supOneSidedGap P hF hbound S ĥ
      have hERM0 : (n : ℝ)⁻¹ * ∑ k, F ĥ (S k) ≤ (n : ℝ)⁻¹ * ∑ k, F i₀ (S k) :=
        hERM i₀
      linarith [hS1, hS2, hS3, hle, hERM0, hsym, hlt]
    have hbad : μ.real _ ≤ μ.real _ := measureReal_mono hsub (measure_ne_top _ _)
    rw [measureReal_compl hGmeas, probReal_univ] at hbad
    linarith [hI, hbad]

/-- Every finite-index class is pointwise separable. -/
private theorem pointwiseSeparable_of_finite {Z ι : Type*} [Finite ι]
    (F : ι → Z → ℝ) : PointwiseSeparable F :=
  ⟨Set.univ, Set.countable_univ, fun i => ⟨fun _ => i, fun _ => Set.mem_univ i,
    fun _ => tendsto_const_nhds⟩⟩

/-- Empirical complexity is bounded by a coordinate bound. -/
private theorem abs_rademacherComplexity_sampleValues_le {Z ι : Type*}
    {F : ι → Z → ℝ} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ i z, |F i z| ≤ B) (S : Fin n → Z) :
    |rademacherComplexity (sampleValues (Set.range F) S)| ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold rademacherComplexity
    rw [Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    exact hB
  · have hsup : ∀ ε : Fin n → Bool,
        |supCorr (sampleValues (Set.range F) S) ε| ≤ n * B := by
      intro ε
      rw [supCorr_sampleValues_eq]
      exact abs_iSup_le (mul_nonneg (Nat.cast_nonneg n) hB) fun i =>
        abs_signCorr_le ε _ fun k => hF i (S k)
    have hcard : (∑ _ε : Fin n → Bool, ((n : ℝ) * B)) = (2 : ℝ) ^ n * (↑n * B) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      norm_cast
    have hsum : |(∑ ε, supCorr (sampleValues (Set.range F) S) ε)| ≤
        (2 : ℝ) ^ n * (↑n * B) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun ε _ => hsup ε).trans (le_of_eq hcard))
    have hc1 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hc2 : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
    change |(n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
      ∑ ε, supCorr (sampleValues (Set.range F) S) ε)| ≤ B
    rw [abs_mul, abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2]
    calc (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ *
          |∑ ε, supCorr (sampleValues (Set.range F) S) ε|) ≤
          (n : ℝ)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (↑n * B))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hc2) hc1
      _ = B := by
          have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          have h2ne : ((2 : ℝ) ^ n) ≠ 0 := ne_of_gt (by positivity)
          have e1 : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * (↑n * B)) = ↑n * B := by
            rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
          rw [e1, ← mul_assoc, inv_mul_cancel₀ hnne, one_mul]

/-- Population complexity of a finite `[0, 1]` class via Massart's lemma. -/
private theorem populationRademacher_le_sqrt_log_card {Z ι : Type*} [MeasurableSpace Z]
    [Fintype ι] (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, F i z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) :
    populationRademacher P F n ≤ √(2 * log (Fintype.card ι) / n) := by
  have hsep : PointwiseSeparable F := pointwiseSeparable_of_finite F
  have hRmeas : Measurable (fun S : Fin n → Z =>
      rademacherComplexity (sampleValues (Set.range F) S)) :=
    measurable_rademacherComplexity_sampleValues_of_pointwiseSeparable hF hbound hsep
  have hRint : Integrable (fun S : Fin n → Z =>
      rademacherComplexity (sampleValues (Set.range F) S))
      (Measure.pi fun _ : Fin n => P) :=
    Integrable.of_bound hRmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun S => by
        rw [Real.norm_eq_abs]
        exact abs_rademacherComplexity_sampleValues_le zero_le_one (fun i z => by
          have h := hbound i z
          rw [Set.mem_Icc] at h
          rw [abs_of_nonneg h.1]
          exact h.2) S)
  have hsq : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → x ^ 2 ≤ 1 := fun x hx => by
    rw [Set.mem_Icc] at hx
    rw [pow_two]
    have h := mul_le_mul_of_nonneg_right hx.2 hx.1
    rw [one_mul] at h
    linarith [h, hx.2]
  have hper : ∀ S : Fin n → Z, rademacherComplexity (sampleValues (Set.range F) S) ≤
      √(2 * log (Fintype.card ι) / n) := by
    intro S
    have hfin : (sampleValues (Set.range F) S).Finite := by
      unfold sampleValues
      exact (Set.finite_range F).image _
    rcases (sampleValues (Set.range F) S).eq_empty_or_nonempty with h0 | hne
    · rw [h0, rademacherComplexity_empty]
      exact Real.sqrt_nonneg _
    · have hnorm : ∀ a ∈ sampleValues (Set.range F) S, ∑ i, a i ^ 2 ≤ (√n) ^ 2 := by
        intro a ha
        obtain ⟨f, hf, rfl⟩ := ha
        obtain ⟨i', rfl⟩ := hf
        change ∑ i, F i' (S i) ^ 2 ≤ (√n) ^ 2
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        calc ∑ i, F i' (S i) ^ 2 ≤ ∑ _i : Fin n, 1 :=
              Finset.sum_le_sum fun i _ => hsq _ (hbound i' (S i))
          _ = (n : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
      have hM := rademacherComplexity_le_of_finite hfin hne (Real.sqrt_nonneg ↑n) hnorm
      have hNpos : 0 < (sampleValues (Set.range F) S).ncard :=
        (Set.ncard_pos hfin).mpr hne
      have hN1 : 1 ≤ (sampleValues (Set.range F) S).ncard := hNpos
      have hlogN : (0 : ℝ) ≤ log ((sampleValues (Set.range F) S).ncard) :=
        log_nonneg (by exact_mod_cast hN1)
      have hY : (0 : ℝ) ≤ 2 * log ((sampleValues (Set.range F) S).ncard) :=
        mul_nonneg (by norm_num) hlogN
      have hbase : √↑n * √(2 * log ((sampleValues (Set.range F) S).ncard)) / ↑n =
          √(2 * log ((sampleValues (Set.range F) S).ncard) / ↑n) := by
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have e1 : (0 : ℝ) ≤ √↑n * √(2 * log ((sampleValues (Set.range F) S).ncard)) /
            ↑n :=
          div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hnR.le
        have e2 : (√↑n * √(2 * log ((sampleValues (Set.range F) S).ncard)) / ↑n) ^ 2 =
            2 * log ((sampleValues (Set.range F) S).ncard) / ↑n := by
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hY]
          have hnne : (n : ℝ) ≠ 0 := hnR.ne'
          field_simp
        have hX : √(2 * log ((sampleValues (Set.range F) S).ncard) / ↑n) =
            √↑n * √(2 * log ((sampleValues (Set.range F) S).ncard)) / ↑n := by
          rw [← e2, Real.sqrt_sq e1]
        exact hX.symm
      have hNcard : (sampleValues (Set.range F) S).ncard ≤ Fintype.card ι := by
        have h1 : (sampleValues (Set.range F) S).ncard ≤ (Set.range F).ncard := by
          unfold sampleValues
          exact Set.ncard_image_le (Set.finite_range F)
        have h2 : (Set.range F).ncard ≤ (Set.univ : Set ι).ncard := by
          rw [← Set.image_univ (f := F)]
          exact Set.ncard_image_le Set.finite_univ
        have h3 : (Set.univ : Set ι).ncard = Fintype.card ι := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        calc (sampleValues (Set.range F) S).ncard ≤ (Set.range F).ncard := h1
          _ ≤ (Set.univ : Set ι).ncard := h2
          _ = Fintype.card ι := h3
      have hlogNcard : log (((sampleValues (Set.range F) S).ncard : ℕ) : ℝ) ≤
          log (Fintype.card ι) :=
        log_le_log (by exact_mod_cast hNpos) (by exact_mod_cast hNcard)
      have hmono : √(2 * log (((sampleValues (Set.range F) S).ncard : ℕ) : ℝ) / ↑n) ≤
          √(2 * log (Fintype.card ι) / ↑n) := by
        gcongr
      calc rademacherComplexity (sampleValues (Set.range F) S)
          ≤ √↑n * √(2 * log ((sampleValues (Set.range F) S).ncard)) / ↑n := hM
        _ = √(2 * log ((sampleValues (Set.range F) S).ncard) / ↑n) := hbase
        _ ≤ √(2 * log (Fintype.card ι) / ↑n) := hmono
  have hC : (∫ S : Fin n → Z, (√(2 * log (Fintype.card ι) / n)) ∂(Measure.pi fun _ :
      Fin n => P)) = √(2 * log (Fintype.card ι) / n) := by
    rw [integral_const, probReal_univ, one_smul]
  have heq : populationRademacher P F n =
      ∫ S, rademacherComplexity (sampleValues (Set.range F) S)
        ∂(Measure.pi fun _ : Fin n => P) := rfl
  rw [heq]
  exact (integral_mono hRint (integrable_const _) hper).trans_eq hC

/-- Population complexity via a uniform covering-number bound. -/
private theorem populationRademacher_le_covering {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, |F i z| ≤ B)
    (hsep : PointwiseSeparable F) {n : ℕ} {α : ℝ≥0} {N : ℕ}
    (hcov : ∀ S : Fin n → Z,
      empiricalCoveringNumber α (sampleValues (Set.range F) S) ≤ N) :
    populationRademacher P F n ≤ (α : ℝ) + B * √(2 * log N / n) := by
  have hIcc : ∀ i z, F i z ∈ Set.Icc (-B) B := fun i z => abs_le.mp (hbound i z)
  have hRmeas : Measurable (fun S : Fin n → Z =>
      rademacherComplexity (sampleValues (Set.range F) S)) :=
    measurable_rademacherComplexity_sampleValues_of_pointwiseSeparable hF hIcc hsep
  have hRint : Integrable (fun S : Fin n → Z =>
      rademacherComplexity (sampleValues (Set.range F) S))
      (Measure.pi fun _ : Fin n => P) :=
    Integrable.of_bound hRmeas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun S => by
        rw [Real.norm_eq_abs]
        exact abs_rademacherComplexity_sampleValues_le hB hbound S)
  have hper : ∀ S : Fin n → Z, rademacherComplexity (sampleValues (Set.range F) S) ≤
      (α : ℝ) + B * √(2 * log N / n) :=
    fun S => rademacherComplexity_sampleValues_le_of_le hB
      (fun f hf i => by
        obtain ⟨j, rfl⟩ := hf
        exact hbound j (S i)) (hcov S)
  have hC : (∫ S : Fin n → Z, ((α : ℝ) + B * √(2 * log N / n)) ∂(Measure.pi fun _ :
      Fin n => P)) = (α : ℝ) + B * √(2 * log N / n) := by
    rw [integral_const, probReal_univ, one_smul]
  have heq : populationRademacher P F n =
      ∫ S, rademacherComplexity (sampleValues (Set.range F) S)
        ∂(Measure.pi fun _ : Fin n => P) := rfl
  rw [heq]
  exact (integral_mono hRint (integrable_const _) hper).trans_eq hC

/-- **Finite-class generalization corollary via Massart's lemma**: for a finite class of
measurable `[0, 1]`-valued losses, with probability at least `1 - δ`, every `i : ι` satisfies
`𝔼_P[F i] ≤ (1/n) ∑ₖ F i (S k) + 2 √(2 log |ι| / n) + √(log (1 / δ) / (2 n))`. It assumes
finiteness, a probability measure, measurability of every `F i`, the unit interval bound, positive
sample size and a positive confidence parameter. -/
theorem rademacher_generalization_finite_highProb {Z ι : Type*} [MeasurableSpace Z]
    [Fintype ι] (P : Measure Z) [IsProbabilityMeasure P]
    {F : ι → Z → ℝ} (hF : ∀ i, Measurable (F i))
    (hbound : ∀ i z, F i z ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n => P).real
      {S | ∀ i : ι, ∫ z, F i z ∂P ≤
        (n : ℝ)⁻¹ * ∑ k, F i (S k) +
          2 * √(2 * log (Fintype.card ι) / n) +
          √(log (1 / δ) / (2 * n))} := by
  set μ := Measure.pi fun _ : Fin n => P
  have hsep : PointwiseSeparable F := pointwiseSeparable_of_finite F
  have hpop := rademacher_generalization_population_highProb P hF hbound hsep hn hδ
  have hRn : 2 * populationRademacher P F n ≤
      2 * √(2 * log (Fintype.card ι) / n) := by
    have h := populationRademacher_le_sqrt_log_card P hF hbound hn
    linarith [h]
  have h10 : (1 - (0 : ℝ)) * √(log (1 / δ) / (2 * n)) =
      √(log (1 / δ) / (2 * n)) := by
    rw [sub_zero, one_mul]
  refine hpop.trans (measureReal_mono fun S hS i => ?_)
  simp only [Set.mem_ofPred_eq] at hS ⊢
  have hSi := hS i
  rw [h10] at hSi
  linarith [hSi, hRn]

/-- **Single-scale covering generalization bound**: combining
`rademacherComplexity_sampleValues_le_of_le`
with `rademacher_generalization_population_highProb`, if `|F i z| ≤ B` and the empirical covering
number at scale `α` is uniformly bounded by `N`, then with probability at least `1 - δ`, every
`i : ι` satisfies
`𝔼_P[F i] ≤ (1/n) ∑ₖ F i (S k) + 2 (α + B √(2 log N / n)) + 2 B √(log (1 / δ) / (2 n))`. It
assumes a probability measure, measurability of every `F i`, the absolute bound `|F i z| ≤ B`,
pointwise separability, positive sample size, the uniform covering bound and a positive confidence
parameter. -/
theorem rademacher_generalization_covering_highProb {Z ι : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] {F : ι → Z → ℝ} {B : ℝ}
    (hF : ∀ i, Measurable (F i)) (hbound : ∀ i z, |F i z| ≤ B)
    (hsep : PointwiseSeparable F) {n : ℕ} (hn : 0 < n) {α : ℝ≥0} {N : ℕ}
    (hcov : ∀ S : Fin n → Z, empiricalCoveringNumber α (sampleValues (Set.range F) S) ≤ N)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin n => P).real
      {S | ∀ i : ι, ∫ z, F i z ∂P ≤
        (n : ℝ)⁻¹ * ∑ k, F i (S k) +
          2 * ((α : ℝ) + B * √(2 * log N / n)) +
          2 * B * √(log (1 / δ) / (2 * n))} := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := hι
    have hev : {S : Fin n → Z | ∀ i : ι, ∫ z, F i z ∂P ≤
        (n : ℝ)⁻¹ * ∑ k, F i (S k) +
          2 * ((α : ℝ) + B * √(2 * log N / n)) +
          2 * B * √(log (1 / δ) / (2 * n))} = Set.univ :=
      Set.eq_univ_of_forall fun S i => False.elim (IsEmpty.false i)
    rw [hev, probReal_univ]
    linarith [hδ]
  · obtain ⟨i₀⟩ := hι
    obtain ⟨z₀⟩ := P.nonempty_of_neZero
    have hB : (0 : ℝ) ≤ B := le_trans (abs_nonneg _) (hbound i₀ z₀)
    have hIcc : ∀ i z, F i z ∈ Set.Icc (-B) B := fun i z => abs_le.mp (hbound i z)
    have hpop := rademacher_generalization_population_highProb P hF hIcc hsep hn hδ
    have hRn : 2 * populationRademacher P F n ≤
        2 * ((α : ℝ) + B * √(2 * log N / n)) := by
      have h := populationRademacher_le_covering P hB hF hbound hsep hcov
      linarith [h]
    have h2B : (B - -B : ℝ) = 2 * B := by ring
    refine hpop.trans (measureReal_mono fun S hS i => ?_)
    simp only [Set.mem_ofPred_eq] at hS ⊢
    have hSi := hS i
    rw [h2B] at hSi
    linarith [hSi, hRn]


end Cslib.MachineLearning.Rademacher
