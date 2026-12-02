/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
public import MathlibExt.Probability.Distributions.ChiSquareMedian
public import MathlibExt.Probability.Statistics.MetaAnalysis
public import MathlibExt.Probability.Statistics.MidpointMedian

/-!
# The genomic control inflation factor

A genome-wide association scan produces 1-df statistics `T_k`, the squared z-scores of the
allelic effects, at a finite set `s` of markers. In the common-inflation model
(`CommonInflationModel`) every null score `Z_k` has law `𝒩(0, λ)` for one factor `λ > 0`, so a
null statistic `Z_k²` has law `λ χ²₁`. The genomic control estimate of `λ` is the median ratio

  `λ̂ = median(T_k : k ∈ s) / m₁`,  `m₁ = (Φ⁻¹(3/4))²`,

with `Φ⁻¹` the standard normal quantile (`cdfQuantile (gaussianReal 0 1)`), `m₁` the median of
`χ²₁` (`ProbabilityTheory.isMedian_chiSquareMeasure_one_iff`) and the median the midpoint median
`Multiset.midpointMedian`: the middle value for an odd number of markers, the average of the two
middle values for an even number, and `0` for no markers.

## Main definitions

* `CommonInflationModel.gcInflationFactor G μ s ω`: the genomic control inflation factor `λ̂` of
  a scan whose z-scores are the null scores of `G` plus association signals `μ`, at the sample
  point `ω`. Its value is `medianRatio s T`, the median ratio of the statistics `T`, an
  undocumented helper that the results below state their facts with.

## Main results

* `CommonInflationModel.hasLaw_sq_and_isMedian_iff`: a null statistic `Z_j²` has law `λ χ²₁`,
  whose only median is `λ m₁`.
* `CommonInflationModel.ae_gcInflationFactor_pos`: with at least one marker and no signal at any
  marker, `λ̂ > 0` almost surely.
* `medianRatio_const_mul`: for `c ≥ 0`, `λ̂(c T) = c λ̂(T)`.
* `midpointMedian_div_medianRatio`: if `λ̂ > 0`, the corrected statistics `T_k / λ̂` have median
  exactly `m₁`, hence median ratio `1`.
* `div_medianRatio_eq`: for `T_k = β̂_k² / V_k`, `T_k / λ̂ = β̂_k² / (λ̂ V_k)`: dividing the
  statistics by `λ̂` is inflating the variances by `λ̂`; likewise for the factor `max(λ̂, 1)`,
  which never enlarges a statistic with a nonnegative variance.
* `midpointMedian_classwise`: correcting each marker of a study by the factor of its own class
  (directly genotyped or imputed), computed from that class's markers only, leaves every class
  with positive factor at median `m₁`.
* `ivwStat_mul_medianRatio`: dividing inverse-variance meta-analysis statistics by their own
  median ratio, when it is positive, is inflating every study's variance by it; the combined
  estimates do not change, and the corrected statistics have median ratio `1`.

Mägi and Morris divide the median by `0.456`, the null median rounded; `m₁` here is the exact
median of `χ²₁`.

## References

* R. Mägi and A. P. Morris, *GWAMA: software for genome-wide association meta-analysis*, BMC
  Bioinformatics 11 (2010), 288, Implementation, "Correcting for population structure".
* B. Devlin and K. Roeder, *Genomic control for association studies*, Biometrics 55 (1999),
  997–1004.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics
open scoped NNReal

namespace MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl

variable {ι : Type*}

/-! ### The median ratio -/

/- The median ratio `median(T_k : k ∈ s) / (Φ⁻¹(3/4))²` of the statistics `T` at the markers of
`s`, with the midpoint median (`0` for no markers). It is the value of the documented
`CommonInflationModel.gcInflationFactor`. -/
noncomputable def medianRatio (s : Finset ι) (T : ι → ℝ) : ℝ :=
  (s.val.map T).midpointMedian / cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2

/-- The median `(Φ⁻¹(3/4))²` of `χ²₁` is positive. -/
private theorem chiSqOneMedian_pos : 0 < cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 :=
  pow_pos (cdfQuantile_gaussianReal_pos ⟨by norm_num, by norm_num⟩) 2

/-- The median ratio depends only on the statistics of the markers of `s`. -/
theorem medianRatio_congr {s : Finset ι} {T T' : ι → ℝ} (h : ∀ k ∈ s, T k = T' k) :
    medianRatio s T = medianRatio s T' := by
  unfold medianRatio
  rw [Multiset.map_congr rfl fun k hk => h k (Finset.mem_def.2 hk)]

/-- **The median ratio is scale-equivariant.** For every finite set `s` of markers, statistics
`T` and real `c ≥ 0`, multiplying every statistic by `c` multiplies the median ratio by `c`:
`median(c T_k : k ∈ s) / m₁ = c · (median(T_k : k ∈ s) / m₁)`, with `m₁ = (Φ⁻¹(3/4))²`. So a
common inflation `T_k = λ U_k` of all statistics, with `λ ≥ 0`, multiplies the estimate computed
from the `U_k` by `λ`. -/
theorem medianRatio_const_mul (s : Finset ι) (T : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    medianRatio s (fun k => c * T k) = c * medianRatio s T := by
  have hmap : (s.val.map fun k => c * T k) = (s.val.map T).map (c * ·) := by
    rw [Multiset.map_map]
    rfl
  unfold medianRatio
  rw [hmap, Multiset.midpointMedian_map_mul hc, mul_div_assoc]

/-- **Corrected statistics have the null median.** Let `λ̂` be the median ratio of the
statistics `T_k`, `k ∈ s`, and suppose `λ̂ > 0`. Then the genomic control statistics `T_k / λ̂`
have midpoint median exactly `m₁ = (Φ⁻¹(3/4))²`, the median of `χ²₁`, so their own median ratio
is `1`: correcting them a second time changes nothing. -/
theorem midpointMedian_div_medianRatio (s : Finset ι) {T : ι → ℝ} (h : 0 < medianRatio s T) :
    (s.val.map fun k => T k / medianRatio s T).midpointMedian =
        cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 ∧
      medianRatio s (fun k => T k / medianRatio s T) = 1 := by
  set m := cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 with hm_def
  have hm : 0 < m := chiSqOneMedian_pos
  set M := (s.val.map T).midpointMedian with hM
  have hL : medianRatio s T = M / m := rfl
  have hMpos : 0 < M := by
    rw [hL] at h
    exact (div_pos_iff_of_pos_right hm).1 h
  have hmap : (s.val.map fun k => T k / medianRatio s T) = (s.val.map T).map ((M / m)⁻¹ * ·) := by
    rw [Multiset.map_map, hL]
    congr 1
    funext k
    simp only [Function.comp_apply, div_eq_inv_mul]
  have hmed : (s.val.map fun k => T k / medianRatio s T).midpointMedian = m := by
    rw [hmap, Multiset.midpointMedian_map_mul (inv_nonneg.2 (div_pos hMpos hm).le), ← hM]
    field_simp
  refine ⟨hmed, ?_⟩
  change (s.val.map fun k => T k / medianRatio s T).midpointMedian / m = 1
  rw [hmed, div_self hm.ne']

/-- **Inflating the variances is dividing the statistics.** Let effect estimates `β̂_j` with
variances `V_j` give the 1-df statistics `T_j = β̂_j² / V_j`, and let `λ̂` be their median ratio
over the markers of `s`. For every marker `k`, dividing its statistic by `λ̂` gives the statistic
of the inflated variance, `T_k / λ̂ = β̂_k² / (λ̂ V_k)`. The same holds for the floored factor
`max(λ̂, 1)`: `T_k / max(λ̂, 1) = β̂_k² / (max(λ̂, 1) V_k)`, and if `V_k ≥ 0` then
`T_k / max(λ̂, 1) ≤ T_k`. -/
theorem div_medianRatio_eq (s : Finset ι) {T β V : ι → ℝ} (hT : ∀ j, T j = β j ^ 2 / V j)
    (k : ι) :
    T k / medianRatio s T = β k ^ 2 / (medianRatio s T * V k) ∧
      T k / max (medianRatio s T) 1 = β k ^ 2 / (max (medianRatio s T) 1 * V k) ∧
      (0 ≤ V k → T k / max (medianRatio s T) 1 ≤ T k) := by
  refine ⟨by rw [hT k, div_div, mul_comm], by rw [hT k, div_div, mul_comm], fun hV => ?_⟩
  exact div_le_self (by rw [hT k]; positivity) (le_max_right _ _)

/-! ### The estimate of a scan in the common-inflation model -/

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Genomic control inflation factor.** Let `G` be a common-inflation model on a measure
space `(Ω, P)`: each marker `k` has a null score `Z_k` (`G.score k`) with law `𝒩(0, λ)` under
`P`, for one factor `λ > 0` (`G.lam`). A genome-wide association scan observes at the markers `k`
of a finite set `s` the 1-df statistics `T_k = (Z_k + μ_k)²`, the squared z-scores, where `μ_k`
is the association signal of marker `k`, a real function on `Ω`; at a null marker `μ_k = 0`, and
its statistic `Z_k²` has law `λ χ²₁`. At a sample point `ω`, the genomic control inflation
factor is the median ratio
$$\hat\lambda(\omega) = \frac{\operatorname{median}(T_k(\omega) : k \in s)}{m_1},
\qquad m_1 = \bigl(\Phi^{-1}(3/4)\bigr)^2,$$
where `Φ⁻¹` is the standard normal quantile function (`cdfQuantile (gaussianReal 0 1)`), `m₁` is
the median of `χ²₁` (`ProbabilityTheory.isMedian_chiSquareMeasure_one_iff`), and the median is
the midpoint median (`Multiset.midpointMedian`): the middle statistic for an odd number of
markers, the average of the two middle statistics for an even number, counting repeated values,
and `0` when `s` is empty, so that then `λ̂ = 0`.

Genomic control divides each statistic by `λ̂`, which is the same as inflating each
effect-estimate variance by `λ̂` (`div_medianRatio_eq`). Mägi and Morris (2010), Implementation,
"Correcting for population structure", define the factor as this median divided by `0.456`, the
null median rounded, and apply it to each study, separately for directly genotyped and imputed
markers (`midpointMedian_classwise`), and to the meta-analysis statistics
(`ivwStat_mul_medianRatio`). -/
noncomputable def CommonInflationModel.gcInflationFactor (G : CommonInflationModel P ι)
    (μ : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) : ℝ :=
  medianRatio s fun k => (G.score k ω + μ k ω) ^ 2

/-- **The null law `λ χ²₁` has median `λ m₁`.** In a common-inflation model with factor `λ`, the
1-df statistic `Z_j²` of every marker `j` has law `λ χ²₁`, the image of `χ²₁` under `x ↦ λ x`, and
a real number `m` is a median of that law if and only if `m = λ m₁`, with
`m₁ = (Φ⁻¹(3/4))²`. So the null law has exactly one median, and dividing it by `m₁` gives
`λ`. -/
theorem CommonInflationModel.hasLaw_sq_and_isMedian_iff (G : CommonInflationModel P ι) (j : ι)
    (m : ℝ) :
    HasLaw (fun ω => G.score j ω ^ 2) ((chiSquareMeasure 1).map (fun x => (G.lam : ℝ) * x)) P ∧
      (IsMedian (P.map fun ω => G.score j ω ^ 2) m ↔
        m = G.lam * cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2) := by
  have hlam := G.lam_pos
  set f : ℝ → ℝ := fun x => (G.lam : ℝ) * x with hf
  have hfm : Measurable f := measurable_const_mul _
  have hlaw : HasLaw (fun ω => G.score j ω ^ 2) ((chiSquareMeasure 1).map f) P := by
    have h := (hasLaw_map (P := chiSquareMeasure 1) hfm.aemeasurable).comp (G.hasLaw_sq_div j)
    convert h using 1
    funext ω
    simp only [Function.comp_apply, hf]
    field_simp
  refine ⟨hlaw, ?_⟩
  rw [hlaw.map_eq]
  have hIic : ((chiSquareMeasure 1).map f).real (Set.Iic m) =
      (chiSquareMeasure 1).real (Set.Iic (m / G.lam)) := by
    rw [map_measureReal_apply hfm measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, hf]
    rw [le_div_iff₀ hlam, mul_comm]
  have hIci : ((chiSquareMeasure 1).map f).real (Set.Ici m) =
      (chiSquareMeasure 1).real (Set.Ici (m / G.lam)) := by
    rw [map_measureReal_apply hfm measurableSet_Ici]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, hf]
    rw [div_le_iff₀ hlam, mul_comm]
  have hiff : IsMedian ((chiSquareMeasure 1).map f) m ↔
      IsMedian (chiSquareMeasure 1) (m / G.lam) := by
    simp only [IsMedian, hIic, hIci]
  rw [hiff, isMedian_chiSquareMeasure_one_iff, div_eq_iff hlam.ne', mul_comm]

/-- **The estimate is almost surely positive when no marker carries a signal.** In a
common-inflation model, let the finite set `s` of markers be nonempty and let every marker of
`s` carry no association signal (`μ_k = 0`). Then `λ̂ > 0` at `P`-almost every sample point:
every null score `Z_k` is almost surely nonzero, since `𝒩(0, λ)` with `λ > 0` has no atoms, so
every statistic `Z_k²` is positive. -/
theorem CommonInflationModel.ae_gcInflationFactor_pos (G : CommonInflationModel P ι)
    {μ : ι → Ω → ℝ} {s : Finset ι} (hs : s.Nonempty) (hμ : ∀ k ∈ s, μ k = 0) :
    ∀ᵐ ω ∂P, 0 < G.gcInflationFactor μ s ω := by
  have h0 (k : ι) : ∀ᵐ ω ∂P, G.score k ω ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) G.lam_ne_zero
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [(G.hasLaw_score k).measure_eq (p := fun x => x = 0) (measurableSet_singleton 0)]
    exact measure_singleton 0
  filter_upwards [(Filter.eventually_all_finset s).2 fun k _ => h0 k] with ω hω
  refine div_pos (Multiset.midpointMedian_pos ?_ fun x hx => ?_) chiSqOneMedian_pos
  · simpa [Finset.val_eq_zero] using hs.ne_empty
  · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
    have hk' : k ∈ s := Finset.mem_def.2 hk
    rw [hμ k hk', Pi.zero_apply, add_zero]
    exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hω k hk')).symm

end Model

/-! ### Use in a meta-analysis -/

/-- **Class-wise genomic control of one study.** A study reports effect estimates `β̂_j` with
variances `V_j`, hence statistics `T_j = β̂_j² / V_j`, at the markers `j` of a finite set `S`,
each marker in a class `K j` (directly genotyped or imputed, in GWAMA). The inflation factor of
class `c` is the median ratio `λ̂_c` of the statistics of the markers of `S` in class `c` only,
and each variance is inflated by the factor of its own class: `V_j^GC = λ̂_{K j} V_j`. For every
class `c` with `λ̂_c > 0`, the corrected statistics `β̂_j² / V_j^GC` of the markers of class `c`
have midpoint median `m₁ = (Φ⁻¹(3/4))²`, so their median ratio is `1`. -/
theorem midpointMedian_classwise {κ : Type*} [DecidableEq κ] (S : Finset ι) (K : ι → κ)
    {T β V : ι → ℝ} (hT : ∀ j, T j = β j ^ 2 / V j) (c : κ)
    (hc : 0 < medianRatio (S.filter fun j => K j = c) T) :
    ((S.filter fun j => K j = c).val.map fun j =>
        β j ^ 2 / (medianRatio (S.filter fun k => K k = K j) T * V j)).midpointMedian =
        cdfQuantile (gaussianReal 0 1) (3 / 4) ^ 2 ∧
      medianRatio (S.filter fun j => K j = c)
        (fun j => β j ^ 2 / (medianRatio (S.filter fun k => K k = K j) T * V j)) = 1 := by
  set Sc := S.filter fun j => K j = c with hSc
  have hon : ∀ j ∈ Sc, β j ^ 2 / (medianRatio (S.filter fun k => K k = K j) T * V j) =
      T j / medianRatio Sc T := by
    intro j hj
    have hKj : K j = c := (Finset.mem_filter.1 hj).2
    rw [hKj, ← hSc, hT j, div_div, mul_comm]
  have hmap : (Sc.val.map fun j =>
      β j ^ 2 / (medianRatio (S.filter fun k => K k = K j) T * V j)) =
      Sc.val.map fun j => T j / medianRatio Sc T :=
    Multiset.map_congr rfl fun j hj => hon j (Finset.mem_def.2 hj)
  rw [hmap, medianRatio_congr hon]
  exact midpointMedian_div_medianRatio Sc hc

/- The inverse-variance fixed-effects statistic `B² / V` of `n` studies with variances `v` and
effect estimates `β`: `B = ∑ᵢ wᵢ βᵢ` with the inverse-variance weights `wᵢ = vᵢ⁻¹ / ∑ⱼ vⱼ⁻¹`
(`MetaAnalysis.inverseVarianceWeights`), and `V = (∑ᵢ vᵢ⁻¹)⁻¹`. -/
noncomputable def ivwStat {n : ℕ} (v β : Fin n → ℝ) : ℝ :=
  (∑ i, MetaAnalysis.inverseVarianceWeights v i * β i) ^ 2 / (∑ i, (v i)⁻¹)⁻¹

/-- **Genome-wide genomic control of a meta-analysis.** Let `n` studies report, at each marker
`j` of a finite set `s`, variances `v_ij` and effect estimates `β̂_ij` (already corrected study
by study, or not). The inverse-variance fixed-effects meta-analysis of marker `j` has combined
estimate `B_j = ∑ᵢ w_ij β̂_ij`, with the weights `w_ij = v_ij⁻¹ / ∑ₗ v_lj⁻¹`, combined variance
`V_j = (∑ᵢ v_ij⁻¹)⁻¹` and statistic `X_j² = B_j² / V_j`. Let `λ̂` be the median ratio of the
`X_j²` over `s`, and suppose `λ̂ > 0`. Then for every marker `j`, dividing `X_j²` by `λ̂` is the
same as inflating every study's variance by `λ̂`: the meta-analysis of the variances `λ̂ v_ij` has
the same weights, hence the same combined estimate `B_j`, the combined variance `λ̂ V_j`, and the
statistic `X_j² / λ̂`. Moreover the corrected statistics `X_j² / λ̂` have median ratio `1`. -/
theorem ivwStat_mul_medianRatio {n : ℕ} (s : Finset ι) (v β : Fin n → ι → ℝ)
    (h : 0 < medianRatio s fun j => ivwStat (v · j) (β · j)) (j : ι) :
    let L := medianRatio s fun j => ivwStat (v · j) (β · j)
    (∀ i, MetaAnalysis.inverseVarianceWeights (fun i => L * v i j) i =
        MetaAnalysis.inverseVarianceWeights (v · j) i) ∧
      (∑ i, (L * v i j)⁻¹)⁻¹ = L * (∑ i, (v i j)⁻¹)⁻¹ ∧
      ivwStat (fun i => L * v i j) (β · j) = ivwStat (v · j) (β · j) / L ∧
      medianRatio s (fun j => ivwStat (v · j) (β · j) / L) = 1 := by
  intro L
  have hL : L ≠ 0 := h.ne'
  have hw : ∀ i, MetaAnalysis.inverseVarianceWeights (fun i => L * v i j) i =
      MetaAnalysis.inverseVarianceWeights (v · j) i := by
    intro i
    simp only [MetaAnalysis.inverseVarianceWeights, mul_inv, ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ (inv_ne_zero hL)]
  have hV : (∑ i, (L * v i j)⁻¹)⁻¹ = L * (∑ i, (v i j)⁻¹)⁻¹ := by
    simp only [mul_inv, ← Finset.mul_sum, inv_inv]
  refine ⟨hw, hV, ?_, (midpointMedian_div_medianRatio s h).2⟩
  simp only [ivwStat, hw, hV]
  rw [div_div, mul_comm]

end MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl
