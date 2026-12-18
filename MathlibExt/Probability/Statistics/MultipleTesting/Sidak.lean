/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Šidák's correction of the smallest of independent uniform p-values

For `n` tests with p-values `p₁, …, pₙ`, Šidák's correction of a p-value `p` is
`1 - (1 - p) ^ n`, applied to the smallest of the `n` p-values. When the `n` p-values are
independent and each uniform on `[0, 1]`, their minimum `M` satisfies
`P(M ≤ x) = 1 - (1 - x) ^ n` for `x ∈ [0, 1]`, so the corrected value `1 - (1 - M) ^ n` is again
uniform on `[0, 1]`.

## Main definitions

* `sidakCorrection n p = 1 - (1 - p) ^ n`.

## Main results

* `measure_inf'_le_eq_of_iIndepFun`: for independent p-values `pᵢ` (`i ∈ s`, `s` a nonempty
  finite set with `n` elements), each uniform on `[0, 1]`, and `x ∈ [0, 1]`,
  `μ {min_{i ∈ s} pᵢ ≤ x} = 1 - (1 - x) ^ n`.
* `hasLaw_sidakCorrection_inf'_of_iIndepFun`: under the same hypotheses, Šidák's correction
  `1 - (1 - min_{i ∈ s} pᵢ) ^ n` of the minimum is uniform on `[0, 1]`.

## Implementation notes

Independence is asked only of the p-values indexed by `s`, as the family `fun i : s => p i`
indexed by the subtype of `s`; uniformity on `[0, 1]` is `HasLaw (p i)
(volume.restrict (Set.Icc 0 1)) μ`, as in `MultipleTesting.Basic`. The minimum's law for a family
indexed by `Fin L` (as a beta law) is also among the conclusions of the cis-QTL theorem
`WantedExt.Biology.CisQTLBetaApproximationWanted.cisQTL_permutation_beta_adjustment` in
`Domains`, which `MathlibExt` cannot import.

## References

* A. V. Segrè, DIAGRAM Consortium, MAGIC investigators, L. Groop, V. K. Mootha, M. J. Daly and
  D. Altshuler, *Common Inherited Variation in Mitochondrial Genes Is Not Enriched for
  Associations with Type 2 Diabetes or Related Glycemic Traits*, PLoS Genetics 6 (2010),
  e1001058, Materials and Methods, Eq. (4).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory ProbabilityTheory

/-- **Šidák's correction.** For a real number $p$ and a natural number $n$ of tests, Šidák's
correction of $p$ is $1 - (1 - p)^n$.

Source: introduced here, for the Šidák correction of [A. V. Segrè et al., *Common Inherited
Variation in Mitochondrial Genes Is Not Enriched for Associations with Type 2 Diabetes or Related
Glycemic Traits* (Materials and Methods, Eq. (4), p. 11)][segre2010mitochondrial], which is stated
there for the most significant of the $N$ SNP p-values of a gene, with $n = N$. -/
def sidakCorrection (n : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ n

@[simp]
theorem sidakCorrection_zero (p : ℝ) : sidakCorrection 0 p = 0 := by
  simp [sidakCorrection]

@[simp]
theorem sidakCorrection_one (p : ℝ) : sidakCorrection 1 p = p := by
  simp [sidakCorrection]

theorem sidakCorrection_mem_Icc (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    sidakCorrection n p ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ 1 - p := sub_nonneg.2 hp.2
  have h1 : 1 - p ≤ 1 := by linarith [hp.1]
  exact ⟨sub_nonneg.2 (pow_le_one₀ h0 h1), sub_le_self _ (pow_nonneg h0 _)⟩

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The minimum of independent uniform p-values.** Let $\mu$ be a measure on a measurable space
$\Omega$, let $s$ be a nonempty finite set with $n$ elements, and let $p_i$ ($i \in s$) be real
random variables on $\Omega$ that are independent under $\mu$, each with the uniform law on
$[0, 1]$ under $\mu$. Then for every $x \in [0, 1]$,
$$\mu\{\omega : \min_{i \in s} p_i(\omega) \le x\} = 1 - (1 - x)^n.$$

Source: derived here. -/
theorem measure_inf'_le_eq_of_iIndepFun {s : Finset ι} (hs : s.Nonempty) {p : ι → Ω → ℝ}
    (hind : iIndepFun (fun i : s => p i) μ)
    (hunif : ∀ i ∈ s, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    μ {ω | s.inf' hs (fun i => p i ω) ≤ x} = ENNReal.ofReal (1 - (1 - x) ^ s.card) := by
  have := hind.isProbabilityMeasure
  -- The minimum exceeds `x` exactly when every p-value of `s` does.
  have hgt : {ω | s.inf' hs (fun i => p i ω) ≤ x}ᶜ =
      ⋂ i ∈ (Finset.univ : Finset s), (fun i : s => p i) i ⁻¹' Set.Ioi x := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Finset.lt_inf'_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Ioi, Finset.mem_univ, forall_const, Subtype.forall]
  have hone (i : s) : μ (p i ⁻¹' Set.Ioi x) = ENNReal.ofReal (1 - x) := by
    rw [← Measure.map_apply_of_aemeasurable (hunif i i.2).aemeasurable measurableSet_Ioi,
      (hunif i i.2).map_eq, Measure.restrict_apply measurableSet_Ioi]
    have heq : Set.Ioi x ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc x 1 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.1.trans h.1.le, h.2⟩⟩
    rw [heq, Real.volume_Ioc]
  have hcompl : μ {ω | s.inf' hs (fun i => p i ω) ≤ x}ᶜ = ENNReal.ofReal ((1 - x) ^ s.card) := by
    rw [hgt, hind.measure_inter_preimage_eq_mul Finset.univ (fun _ _ => measurableSet_Ioi)]
    simp only [hone, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [ENNReal.ofReal_pow (sub_nonneg.2 hx.2)]
  have hnull : NullMeasurableSet {ω | s.inf' hs (fun i => p i ω) ≤ x}ᶜ μ := by
    rw [hgt]
    exact NullMeasurableSet.biInter (Set.to_countable _)
      fun i _ => (hunif i i.2).aemeasurable.nullMeasurable measurableSet_Ioi
  have h := prob_compl_eq_one_sub₀ hnull
  rw [compl_compl] at h
  rw [h, hcompl, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.2 hx.2) _)]

/-- **Šidák's correction of the minimum of independent uniform p-values is uniform.** Let $\mu$ be
a measure on a measurable space $\Omega$, let $s$ be a nonempty finite set with $n$ elements, and
let $p_i$ ($i \in s$) be real random variables on $\Omega$ that are independent under $\mu$, each
with the uniform law on $[0, 1]$ under $\mu$. Then Šidák's correction of their minimum,
$1 - (1 - \min_{i \in s} p_i)^n$, has the uniform law on $[0, 1]$ under $\mu$.

Source: derived here. -/
theorem hasLaw_sidakCorrection_inf'_of_iIndepFun {s : Finset ι} (hs : s.Nonempty)
    {p : ι → Ω → ℝ} (hind : iIndepFun (fun i : s => p i) μ)
    (hunif : ∀ i ∈ s, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    HasLaw (fun ω => sidakCorrection s.card (s.inf' hs (fun i => p i ω)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) μ := by
  have := hind.isProbabilityMeasure
  have hn : s.card ≠ 0 := (Finset.card_pos.2 hs).ne'
  have hmeas : AEMeasurable (fun ω => s.inf' hs (fun i => p i ω)) μ := by
    have h : AEMeasurable (s.inf' hs p) μ :=
      Finset.inf'_induction hs p (p := fun f => AEMeasurable f μ)
        (fun f hf g hg => hf.inf hg) fun i hi => (hunif i hi).aemeasurable
    rwa [show (fun ω => s.inf' hs fun i => p i ω) = s.inf' hs p from
      funext fun ω => (Finset.inf'_apply hs p ω).symm]
  -- Almost surely every p-value of `s`, hence their minimum, lies in `[0, 1]`.
  have hbound : ∀ᵐ ω ∂μ, s.inf' hs (fun i => p i ω) ∈ Set.Icc (0 : ℝ) 1 := by
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, p i ω ∈ Set.Icc (0 : ℝ) 1 :=
      (Filter.eventually_all_finset s).2 fun i hi =>
        ((hunif i hi).ae_iff measurableSet_Icc.mem).2 (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hall] with ω hω
    obtain ⟨j, hj⟩ := hs
    exact ⟨Finset.le_inf' _ _ fun i hi => (hω i hi).1, (Finset.inf'_le _ hj).trans (hω j hj).2⟩
  have hYbound : ∀ᵐ ω ∂μ,
      sidakCorrection s.card (s.inf' hs (fun i => p i ω)) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hbound] with ω hω
    exact sidakCorrection_mem_Icc _ hω
  have hY : AEMeasurable (fun ω => sidakCorrection s.card (s.inf' hs (fun i => p i ω))) μ :=
    (show Measurable (sidakCorrection s.card) by unfold sidakCorrection; fun_prop
      ).comp_aemeasurable hmeas
  refine ⟨hY, Measure.ext_of_Iic _ _ fun t => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hY measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht0 | ht0
  · have he : (fun ω => sidakCorrection s.card (s.inf' hs (fun i => p i ω))) ⁻¹' Set.Iic t
        =ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [hYbound] with ω hω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact ht0.trans_le hω.1
    have hI : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hy h0
      linarith
    rw [measure_congr he, measure_empty, hI, measure_empty]
  rcases le_or_gt t 1 with ht1 | ht1
  · set c := (1 - t) ^ ((s.card : ℝ)⁻¹) with hc
    have hc0 : 0 ≤ c := Real.rpow_nonneg (sub_nonneg.2 ht1) _
    have hc1 : c ≤ 1 := Real.rpow_le_one (sub_nonneg.2 ht1) (by linarith) (by positivity)
    have hcn : c ^ s.card = 1 - t := Real.rpow_inv_natCast_pow (sub_nonneg.2 ht1) hn
    have he : (fun ω => sidakCorrection s.card (s.inf' hs (fun i => p i ω))) ⁻¹' Set.Iic t
        =ᵐ[μ] {ω | s.inf' hs (fun i => p i ω) ≤ 1 - c} := by
      filter_upwards [hbound] with ω hω
      simp only [Set.mem_preimage, Set.mem_Iic, sidakCorrection]
      rw [sub_le_comm, ← hcn, pow_le_pow_iff_left₀ hc0 (sub_nonneg.2 hω.2) hn]
      constructor <;> intro h <;> linarith
    have hI : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h, h0, -⟩
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        exact ⟨h, h0, h.trans ht1⟩
    rw [measure_congr he, measure_inf'_le_eq_of_iIndepFun hs hind hunif
      ⟨by linarith, by linarith⟩, sub_sub_cancel, hcn, sub_sub_cancel, hI, Real.volume_Icc,
      sub_zero]
  · have he : (fun ω => sidakCorrection s.card (s.inf' hs (fun i => p i ω))) ⁻¹' Set.Iic t
        =ᵐ[μ] (Set.univ : Set Ω) := by
      filter_upwards [hYbound] with ω hω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact hω.2.trans ht1.le
    have hI : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, and_iff_right_iff_imp]
      intro h
      linarith [h.2]
    rw [measure_congr he, measure_univ, hI, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

end MathlibExt.Probability.Statistics.MultipleTesting
