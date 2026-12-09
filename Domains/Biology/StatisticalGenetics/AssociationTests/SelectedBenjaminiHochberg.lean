/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The rejection-count contribution argument adapts
facebookresearch/atlas-lean, revision dac6e010f33abbdf3a4b76b6eca7d2f72ba6eaaf,
MathlibExt/Probability/Statistics/MultipleTesting/BenjaminiHochberg.lean.
Copyright (c) Meta Platforms, Inc. and affiliates; Apache License 2.0.
Authors: the contributors to that repository.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.Calibration
public import Mathlib.Data.Fintype.EquivFin


/-!
# Benjamini–Hochberg control for selected hypotheses

`WantedExt.Biology.SelectedBenjaminiHochbergWanted.selectedBHRejections` applies BH
within a selected family using the ambient-family thresholds.

## Main results

* [`WantedExt.Biology.SelectedBenjaminiHochbergWanted.integral_falseDiscoveryProportion_selectedBHRejections_le`](https://doi.org/10.1534/genetics.116.193987):
  selected FDR control under uniform null laws, PRDS, measurable rejection events and a
  measurable rejection count that is antitone on the p-value cube and agrees almost surely.

## References

* D. Brzyski, C. B. Peterson, P. Sobczyk, E. J. Candès, M. Bogdan and C. Sabatti,
  "Controlling the rate of GWAS false discoveries", Genetics 205 (2017), 61–75,
  Eq. (1), Theorem 1 and its Appendix proof, https://doi.org/10.1534/genetics.116.193987.
* Y. Benjamini and D. Yekutieli, "The control of the false discovery rate in multiple testing
  under dependency", Annals of Statistics 29 (2001), 1165–1188,
  https://doi.org/10.1214/aos/1013699998.
-/

@[expose] public section

namespace WantedExt.Biology.SelectedBenjaminiHochbergWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExt.Biology.StatisticalGenetics.AssociationTests.Calibration

/-- Apply BH to the selected family at level `q * S.card / M` and return the original
hypothesis indices. The empty selected family has no rejections. For nonempty `S`, the
step-up thresholds are `q * k / M`. -/
noncomputable def selectedBHRejections (M : ℕ) (q : ℝ) (S : Finset (Fin M))
    (p : Fin M → ℝ) : Finset (Fin M) := by
  classical
  let e := S.equivFin.symm
  exact (bhRejections (q * S.card / M) (fun k => p (e k).val)).image
    (fun k => (e k).val)

private theorem selected_self_consistent (M : ℕ) (q : ℝ) (hq : 0 ≤ q)
    (S : Finset (Fin M)) (p : Fin M → ℝ) (i : Fin M)
    (hi : i ∈ selectedBHRejections M q S p) :
    p i ≤ q * (selectedBHRejections M q S p).card / M := by
  classical
  let e := S.equivFin.symm
  have hinj : Function.Injective (fun k => (e k).val) := by
    intro a b h
    exact e.injective (Subtype.ext h)
  have hlevel : 0 ≤ q * S.card / M := by positivity
  have hc : (selectedBHRejections M q S p).card =
      bhIndex (q * S.card / M) (fun k => p (e k).val) := by
    rw [selectedBHRejections, Finset.card_image_of_injective _ hinj,
      card_bhRejections hlevel]
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))
  have hthreshold : (q * S.card / M) *
      bhIndex (q * S.card / M) (fun k => p (e k).val) / S.card =
      q * bhIndex (q * S.card / M) (fun k => p (e k).val) / M := by
    field_simp
  rw [hc]
  exact (Finset.mem_filter.mp hk).2.trans_eq hthreshold

private def clamp (M : ℕ) (x : Fin M → ℝ) : Fin M → ℝ :=
  fun j => max 0 (min 1 (x j))

private theorem measurable_clamp (M : ℕ) : Measurable (clamp M) :=
  Measurable.of_eval fun j => measurable_const.max
    (measurable_const.min (measurable_pi_apply j))

private theorem clamp_monotone (M : ℕ) : Monotone (clamp M) := by
  intro x y hxy j
  exact max_le_max le_rfl (min_le_min le_rfl (hxy j))

private theorem clamp_mem (M : ℕ) (x : Fin M → ℝ) :
    clamp M x ∈ Set.Icc (0 : Fin M → ℝ) 1 := by
  constructor
  · intro j
    exact le_max_left _ _
  · intro j
    exact max_le zero_le_one (min_le_left _ _)

private theorem clamp_eq (M : ℕ) (x : Fin M → ℝ)
    (hx : x ∈ Set.Icc (0 : Fin M → ℝ) 1) : clamp M x = x := by
  funext j
  exact (max_eq_right ((min_eq_right (hx.2 j)).symm ▸ hx.1 j)).trans
    (min_eq_right (hx.2 j))

private theorem integral_count_contribution_le (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ) (hM : 0 < M)
    (p : Fin M → Ω → ℝ) (hp : ∀ i, Measurable (p i))
    (H0 : Finset (Fin M)) (hprds : IsPRDSOn μ p H0) (i : Fin M) (hi : i ∈ H0)
    (hnull : IsValidPValue μ (p i)) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (κ : (Fin M → ℝ) → ℕ) (hκ : Measurable κ) (hanti : Antitone κ) :
    (∫ ω, (∑ k ∈ Finset.Icc 1 M,
      {ω | p i ω ≤ q * (k : ℝ) / M ∧ κ (fun j => p j ω) = k}.indicator
        (fun _ => 1 / (k : ℝ)) ω) ∂μ) ≤ q / M := by
  classical
  have hm : 0 < M := hM
  have hm' : (M : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let t : ℕ → ℝ := fun k => q * (k : ℝ) / M
  let D : ℕ → Set (Fin M → ℝ) := fun j => {x | κ x ≤ j}
  have hD (j : ℕ) : MeasurableSet (D j) := measurableSet_le hκ measurable_const
  have hDup (j : ℕ) : IsUpperSet (D j) :=
    fun _ _ hxy hx => (hanti hxy).trans hx
  have hP : Measurable (fun ω j => p j ω) := Measurable.of_eval hp
  let a : ℕ → ℝ → ℝ := fun j s => μ.real ({ω | (fun l => p l ω) ∈ D j} ∩ {ω | p i ω ≤ s})
  let π : ℝ → ℝ := fun s => μ.real {ω | p i ω ≤ s}
  let ρ : ℕ → ℝ → ℝ := fun j s => a j s / π s
  have ha_le (j : ℕ) (s : ℝ) : a j s ≤ π s := measureReal_mono Set.inter_subset_right
  have ha_nonneg (j : ℕ) (s : ℝ) : 0 ≤ a j s := measureReal_nonneg
  have hcross (j : ℕ) {s u : ℝ} (hsu : s ≤ u) : a j s * π u ≤ a j u * π s := by
    have h := hprds.measure_inter_mul_le hp hi (hD j) (hDup j) hsu
    simp only [a, π, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) h
  have hρ_mono (j : ℕ) {s u : ℝ} (hsu : s ≤ u) : ρ j s ≤ ρ j u := by
    rcases (measureReal_nonneg : 0 ≤ π s).eq_or_lt with h0 | hpos
    · have : a j s = 0 := le_antisymm ((ha_le j s).trans h0.symm.le) (ha_nonneg j s)
      simp only [ρ, this, zero_div]
      exact div_nonneg (ha_nonneg j u) measureReal_nonneg
    · have hpos' : 0 < π u :=
        hpos.trans_le (measureReal_mono fun ω (hω : p i ω ≤ s) => hω.trans hsu)
      exact (div_le_div_iff₀ hpos hpos').mpr (hcross j hsu)
  have hA (k : ℕ) (hk : 1 ≤ k) (s : ℝ) :
      μ.real {ω | p i ω ≤ s ∧ κ (fun j => p j ω) = k} =
        a k s - a (k - 1) s := by
    have hunion : {ω | (fun l => p l ω) ∈ D k} ∩ {ω | p i ω ≤ s} =
        {ω | p i ω ≤ s ∧ κ (fun j => p j ω) = k} ∪
          ({ω | (fun l => p l ω) ∈ D (k - 1)} ∩ {ω | p i ω ≤ s}) := by
      ext ω
      simp only [D, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge (κ (fun j => p j ω)) k with h | h
        · exact Or.inr ⟨by omega, h2⟩
        · exact Or.inl ⟨h2, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h2.le, h1⟩
        · exact ⟨by omega, h2⟩
    have hdisj : Disjoint
        {ω | p i ω ≤ s ∧ κ (fun j => p j ω) = k}
        ({ω | (fun l => p l ω) ∈ D (k - 1)} ∩ {ω | p i ω ≤ s}) := by
      refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
      simp only [D, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      omega
    have h := measureReal_union (μ := μ) hdisj ((hP (hD (k - 1))).inter
      (measurableSet_le (hp i) measurable_const))
    simp only [a]
    rw [hunion, h]
    ring
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
      μ.real {ω | p i ω ≤ q * (k : ℝ) / M ∧
          κ (fun j => p j ω) = k} * (1 / (k : ℝ)) ≤
        q / M * (ρ k (t k) - ρ (k - 1) (t k)) := by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    set A := μ.real {ω | p i ω ≤ q * (k : ℝ) / M ∧
      κ (fun j => p j ω) = k} with hAdef
    have hΔ : ρ k (t k) - ρ (k - 1) (t k) = A / π (t k) := by
      simp only [ρ]
      rw [← sub_div]
      exact congrArg (· / π (t k)) (hA k hk1 (t k)).symm
    rw [hΔ]
    have hAle : A ≤ π (t k) := measureReal_mono fun ω hω => hω.1
    have hπt : π (t k) ≤ t k := valid_measureReal_le hnull (by dsimp [t]; positivity)
      (by
        dsimp only [t]
        apply (div_le_one (by exact_mod_cast hm)).2
        exact (mul_le_mul_of_nonneg_right hq₁ (Nat.cast_nonneg k)).trans
          (by simpa only [one_mul] using (show (k : ℝ) ≤ M by exact_mod_cast hk2)))
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hA0 : 0 ≤ A := measureReal_nonneg
    rcases (measureReal_nonneg : 0 ≤ π (t k)).eq_or_lt with h0 | hpos
    · have : A = 0 := le_antisymm (hAle.trans h0.symm.le) hA0
      simp [this]
    · have hπ0 : π (t k) ≠ 0 := hpos.ne'
      calc A * (1 / (k : ℝ)) = A / π (t k) * π (t k) / k := by field_simp
        _ ≤ A / π (t k) * t k / k := by gcongr
        _ = q / M * (A / π (t k)) := by simp only [t]; field_simp
  have hevent (k : ℕ) : MeasurableSet {ω | p i ω ≤ q * (k : ℝ) / M ∧
      κ (fun j => p j ω) = k} :=
    (measurableSet_le (hp i) measurable_const).inter
      (measurableSet_eq_fun (hκ.comp hP) measurable_const)
  have hρm : ρ M (t M) ≤ 1 := div_le_one_of_le₀ (ha_le M (t M)) measureReal_nonneg
  have hsum : (∑ k ∈ Finset.Icc 1 M, (ρ k (t k) - ρ (k - 1) (t k))) ≤
      ρ M (t M) - ρ 0 (t 0) := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 M, (ρ k (t k) - ρ (k - 1) (t (k - 1))) := by
        apply Finset.sum_le_sum
        intro k hk
        apply sub_le_sub_left
        apply hρ_mono (k - 1)
        dsimp only [t]
        gcongr
        exact Nat.sub_le _ _
      _ = ρ M (t M) - ρ 0 (t 0) := by
        simpa only [Nat.add_sub_cancel, Nat.sub_self] using
          Finset.sum_Icc_sub (by omega : 1 ≤ M) (fun k => ρ (k - 1) (t (k - 1)))
  rw [integral_finsetSum (Finset.Icc 1 M) (fun (k : ℕ) _ =>
    (integrable_const (μ := μ) (1 / (k : ℝ))).indicator (hevent k))]
  simp_rw [integral_indicator_const _ (hevent _), smul_eq_mul]
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 M, q / M * (ρ k (t k) - ρ (k - 1) (t k)) :=
      Finset.sum_le_sum hterm
    _ = q / M * ∑ k ∈ Finset.Icc 1 M, (ρ k (t k) - ρ (k - 1) (t k)) := by rw [Finset.mul_sum]
    _ ≤ q / M * (ρ M (t M) - ρ 0 (t 0)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ q / M * 1 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h0 : 0 ≤ ρ 0 (t 0) := div_nonneg (ha_nonneg 0 (t 0)) measureReal_nonneg
      linarith
    _ = q / M := mul_one _

/-- **Selected Benjamini–Hochberg FDR control.** For a nonempty finite family of `M`
hypotheses with measurable p-values in `[0, 1]`, uniform true-null p-values, and PRDS on
`H0`, apply BH to the data-dependent selected family `S` at level `q * |S| / M`, where
`0 ≤ q ≤ 1`. If the number of rejections is nonincreasing in each original p-value,
then the expected selective false discovery proportion is at most `q * |H0| / M ≤ q`.

Selection may depend on the full data: `hcount` requires only its rejection count to
factor, almost surely, through the p-value vector. `hmonotone` imposes coordinatewise
monotonicity on the p-value cube. Measurability of that count function and of rejection
events makes the source's probability statements explicit. Empty selections are allowed.

Source: D. Brzyski, C. B. Peterson, P. Sobczyk, E. J. Candès, M. Bogdan and C. Sabatti,
"Controlling the rate of GWAS false discoveries", Genetics 205 (2017), 61–75,
Eq. (1), Theorem 1 and its Appendix proof, https://doi.org/10.1534/genetics.116.193987;
Y. Benjamini and D. Yekutieli, "The control of the false discovery rate in multiple testing
under dependency", Annals of Statistics 29 (2001), 1165–1188,
https://doi.org/10.1214/aos/1013699998. -/
public theorem integral_falseDiscoveryProportion_selectedBHRejections_le
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℕ) (hM : 0 < M) (p : Fin M → Ω → ℝ)
    (hp : ∀ i, Measurable (p i))
    (hp_unit : ∀ i, ∀ᵐ ω ∂μ, p i ω ∈ Set.Icc (0 : ℝ) 1)
    (H0 : Finset (Fin M))
    (hnull : ∀ i ∈ H0, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (hprds : DependenceRegime.Holds .prds μ p H0)
    (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (S : Ω → Finset (Fin M))
    (hR : ∀ i, MeasurableSet {ω | i ∈ selectedBHRejections M q (S ω) (fun j => p j ω)})
    (rejectionCount : (Fin M → ℝ) → ℕ) (hcount_measurable : Measurable rejectionCount)
    (hcount : ∀ᵐ ω ∂μ,
      (selectedBHRejections M q (S ω) (fun j => p j ω)).card =
        rejectionCount (fun j => p j ω))
    (hmonotone : AntitoneOn rejectionCount (Set.Icc (0 : Fin M → ℝ) 1)) :
    (∫ ω, falseDiscoveryProportion H0
      (selectedBHRejections M q (S ω) (fun j => p j ω)) ∂μ) ≤ q * H0.card / M ∧
    q * H0.card / M ≤ q
    := by
  classical
  let P : Ω → Fin M → ℝ := fun ω j => p j ω
  have hP : Measurable P := Measurable.of_eval hp
  let κ : (Fin M → ℝ) → ℕ := fun x => rejectionCount (clamp M x)
  have hκ : Measurable κ := hcount_measurable.comp (measurable_clamp M)
  have hanti : Antitone κ := fun _ _ hxy =>
    hmonotone (clamp_mem M _) (clamp_mem M _) (clamp_monotone M hxy)
  have hunit : ∀ᵐ ω ∂μ, P ω ∈ Set.Icc (0 : Fin M → ℝ) 1 := by
    filter_upwards [ae_all_iff.mpr hp_unit] with ω hω
    exact ⟨fun j => (hω j).1, fun j => (hω j).2⟩
  let R : Ω → Finset (Fin M) := fun ω => selectedBHRejections M q (S ω) (P ω)
  have hcount' : ∀ᵐ ω ∂μ, (R ω).card = κ (P ω) := by
    filter_upwards [hunit, hcount] with ω hunitω hcountω
    simpa only [κ, clamp_eq M (P ω) hunitω] using hcountω
  have hfdp_meas : AEStronglyMeasurable (fun ω => falseDiscoveryProportion H0 (R ω)) μ := by
    let G : Ω → ℝ := fun ω => ∑ i ∈ H0, {ω | i ∈ R ω}.indicator
      (fun ω => 1 / max (κ (P ω) : ℝ) 1) ω
    have hG : Measurable G := Finset.measurable_sum H0 fun i _ =>
      ((measurable_of_countable (fun n : ℕ => 1 / max (n : ℝ) 1)).comp
        (hκ.comp hP)).indicator (hR i)
    apply hG.aestronglyMeasurable.congr
    filter_upwards [hcount'] with ω hω
    simp only [G, fdp_eq_sum, Set.indicator_apply, Set.mem_ofPred_eq, hω]
  have hfdp_int : Integrable (fun ω => falseDiscoveryProportion H0 (R ω)) μ :=
    (integrable_const (1 : ℝ)).mono' hfdp_meas (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (falseDiscoveryProportion_nonneg H0 (R ω))]
      exact falseDiscoveryProportion_le_one H0 (R ω))
  let F : Fin M → Ω → ℝ := fun i ω => ∑ k ∈ Finset.Icc 1 M,
    {ω | p i ω ≤ q * (k : ℝ) / M ∧ κ (P ω) = k}.indicator
      (fun _ => 1 / (k : ℝ)) ω
  have hF (i : Fin M) : Integrable (F i) μ := by
    apply integrable_finsetSum
    intro k hk
    exact (integrable_const (1 / (k : ℝ))).indicator
      ((measurableSet_le (hp i) measurable_const).inter
        (measurableSet_eq_fun (hκ.comp hP) measurable_const))
  have hle : ∀ᵐ ω ∂μ, falseDiscoveryProportion H0 (R ω) ≤ ∑ i ∈ H0, F i ω := by
    filter_upwards [hcount'] with ω hω
    rw [fdp_eq_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hiR : i ∈ R ω
    · have hr1 : 1 ≤ (R ω).card := Finset.one_le_card.mpr ⟨i, hiR⟩
      have hrM : (R ω).card ≤ M := by simpa using Finset.card_le_univ (R ω)
      have hr : (R ω).card ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hr1, hrM⟩
      have hthreshold := selected_self_consistent M q hq₀ (S ω) (P ω) i hiR
      have hevent : ω ∈ {ω | p i ω ≤ q * ((R ω).card : ℝ) / M ∧
          κ (P ω) = (R ω).card} := ⟨hthreshold, hω.symm⟩
      have hterm : F i ω = 1 / ((R ω).card : ℝ) := by
        dsimp only [F]
        rw [Finset.sum_eq_single (R ω).card]
        · exact Set.indicator_of_mem hevent (fun _ : Ω => 1 / ((R ω).card : ℝ))
        · intro k hk hkr
          apply Set.indicator_of_notMem (f := fun _ : Ω => 1 / (k : ℝ))
          rintro ⟨_, heq⟩
          exact hkr (heq.symm.trans hω.symm)
        · exact fun h => (h hr).elim
      rw [ite_eq_left hiR, hterm, max_eq_left (by exact_mod_cast hr1)]
    · rw [ite_eq_right hiR]
      apply Finset.sum_nonneg
      intro k hk
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  constructor
  · calc
      _ ≤ ∫ ω, ∑ i ∈ H0, F i ω ∂μ := integral_mono_ae hfdp_int
        (integrable_finsetSum H0 fun i _ => hF i) hle
      _ = ∑ i ∈ H0, ∫ ω, F i ω ∂μ := integral_finsetSum H0 fun i _ => hF i
      _ ≤ ∑ _i ∈ H0, q / M := Finset.sum_le_sum fun i hi =>
        integral_count_contribution_le Ω μ M hM p hp H0 hprds i hi
          (isValidPValue_of_hasLaw_uniform (hnull i hi)) q hq₀ hq₁ κ hκ hanti
      _ = q * H0.card / M := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  · have hcard : (H0.card : ℝ) ≤ M := by
      exact_mod_cast (show H0.card ≤ M by simpa using Finset.card_le_univ H0)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    exact (div_le_iff₀ hMpos).mpr (mul_le_mul_of_nonneg_left hcard hq₀)

end WantedExt.Biology.SelectedBenjaminiHochbergWanted
