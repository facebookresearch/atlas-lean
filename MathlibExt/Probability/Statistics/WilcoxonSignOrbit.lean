/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Measurement.Scales
public import MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.Linarith

/-!
# The exact continuous symmetric null law of the Wilcoxon signed-rank statistic

For fixed nonzero magnitudes with distinct ranks, the `2^n` sign choices give
the subset-sum counts independently of the permutation of those ranks.
This is the finite combinatorial part of the exact signed-rank null law.
The joint law of independent symmetric coordinates is invariant under sign
flips. Continuity excludes zero coordinates and magnitude ties almost surely.
Finite averaging of the orbit-count identity gives the exact null law, even
when the coordinate laws differ.

## References

* F. Wilcoxon, "Individual comparisons by ranking methods",
  Biometrics Bull. 1 (1945), 80–83.
-/

@[expose] public section

open MathlibExt.Probability.Statistics.Measurement (sampleRank)
open scoped ENNReal

namespace WantedExt.Probability.Statistics.WilcoxonSignedRankWanted

/-- **Signed-rank statistic.** The statistic `W⁺`, the sum over the positive `x_i` of the rank
`sampleRank (fun j => |x_j|) i = 1 + #{j | |x_j| < |x_i|}` of `|x_i|`. -/
noncomputable def signedRankStatistic {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), sampleRank (fun j => |x j|) i

end WantedExt.Probability.Statistics.WilcoxonSignedRankWanted

namespace MathlibExt.Probability.Statistics.WilcoxonSignOrbit

open WantedExt.Probability.Statistics.WilcoxonSignedRankWanted
open MathlibExt.Probability.Statistics.WilcoxonSubsetSumMoments

open MeasureTheory ProbabilityTheory

/-- Flip precisely the coordinates in `S`. -/
noncomputable def coordinateSignFlip {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (i : Fin n) : ℝ := if i ∈ S then -x i else x i

/-- The joint law of independent symmetric coordinates is invariant under
any fixed collection of coordinate sign flips. Identical marginal laws are
not required. -/
theorem map_coordinateSignFlip_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (D : Fin n → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D μ)
    (hsymm : ∀ i, μ.map (D i) = μ.map (fun ω => -D i ω)) (S : Finset (Fin n)) :
    μ.map (fun ω => coordinateSignFlip S (fun i => D i ω)) = μ.map (fun ω i => D i ω) := by
  classical
  let f : Fin n → ℝ → ℝ := fun i x => if i ∈ S then -x else x
  have hf : ∀ i, Measurable (f i) := by
    intro i
    by_cases hi : i ∈ S
    · simpa only [f, ite_eq_left hi] using measurable_neg
    · simpa only [f, ite_eq_right hi] using (measurable_id' : Measurable (fun x : ℝ => x))
  have hlaw : ∀ i, HasLaw (f i ∘ D i) (μ.map (D i)) μ := by
    intro i
    by_cases hi : i ∈ S
    · refine ⟨(hf i).comp_aemeasurable (hD i).aemeasurable, ?_⟩
      simpa only [f, ite_eq_left hi, Function.comp_def] using (hsymm i).symm
    · simpa only [f, ite_eq_right hi, Function.comp_def] using hasLaw_map (hD i).aemeasurable
  have hflip := (hind.comp f hf).hasLaw_pi hlaw
  have horiginal := hind.hasLaw_pi (fun i => hasLaw_map (hD i).aemeasurable)
  change μ.map (fun ω i => if i ∈ S then -D i ω else D i ω) = _
  simpa only [f, Function.comp_def] using hflip.map_eq.trans horiginal.map_eq.symm

private theorem ae_ne_of_indep_noAtoms {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (hcont : NoAtoms (μ.map Y)) : ∀ᵐ ω ∂μ, X ω ≠ Y ω := by
  have hdiag : MeasurableSet (Set.diagonal ℝ) := isClosed_diagonal.measurableSet
  have hnull : ((μ.map X).prod (μ.map Y)) (Set.diagonal ℝ) = 0 := by
    rw [Measure.prod_apply hdiag]
    have hsection (x : ℝ) : (μ.map Y) (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := by
      have heq : Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := by
        ext y
        simp [Set.diagonal, eq_comm]
      rw [heq]
      by_contra hne
      exact hcont.not_isAtom {x}
        (Measure.isAtom_singleton_iff.mpr (pos_iff_ne_zero.mpr hne))
    simp [hsection]
  have hlaw := hind.hasLaw_prod (hasLaw_map hX.aemeasurable) (hasLaw_map hY.aemeasurable)
  have hpre : μ {ω | X ω = Y ω} = 0 := by
    have ht := hlaw.measure_eq (p := fun z : ℝ × ℝ => z ∈ Set.diagonal ℝ) hdiag
    change μ {ω | X ω = Y ω} = ((μ.map X).prod (μ.map Y)) (Set.diagonal ℝ) at ht
    exact ht.trans hnull
  rw [ae_iff]
  simpa only [not_not] using hpre

/-- Independent continuous symmetric coordinates are nonzero and have
pairwise distinct absolute values almost surely, even when their marginal
laws differ. -/
theorem ae_nonzero_abs_injective {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (D : Fin n → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D μ)
    (hcont : ∀ i, NoAtoms (μ.map (D i)))
    (hsymm : ∀ i, μ.map (D i) = μ.map (fun ω => -D i ω)) :
    ∀ᵐ ω ∂μ, (∀ i, D i ω ≠ 0) ∧ Function.Injective (fun i => |D i ω|) := by
  have hnonzero : ∀ i, ∀ᵐ ω ∂μ, D i ω ≠ 0 := by
    intro i
    have hnull : μ {ω | D i ω = 0} = 0 := by
      have ht := (hasLaw_map (P := μ) (X := D i) (hD i).aemeasurable).measure_eq
        (p := fun x : ℝ => x = 0) (measurableSet_singleton 0)
      change μ {ω | D i ω = 0} = (μ.map (D i)) {0} at ht
      have hz : (μ.map (D i)) {0} = 0 := by
        by_contra hne
        exact (hcont i).not_isAtom {0}
          (Measure.isAtom_singleton_iff.mpr (pos_iff_ne_zero.mpr hne))
      exact ht.trans hz
    rw [ae_iff]
    simpa only [not_not] using hnull
  have hpair : ∀ i j, i ≠ j → ∀ᵐ ω ∂μ, |D i ω| ≠ |D j ω| := by
    intro i j hij
    have heq := ae_ne_of_indep_noAtoms μ (D i) (D j) (hD i) (hD j)
      (hind.indepFun hij) (hcont j)
    have hnegCont : NoAtoms (μ.map (fun ω => -D j ω)) := hsymm j ▸ hcont j
    have hneg := ae_ne_of_indep_noAtoms μ (D i) (fun ω => -D j ω)
      (hD i) (hD j).neg
      (by simpa only [Function.comp_def, id_eq] using
        (hind.indepFun hij).comp measurable_id measurable_neg) hnegCont
    filter_upwards [heq, hneg] with ω heq hneg
    intro habs
    by_cases hi : 0 ≤ D i ω
    · by_cases hj : 0 ≤ D j ω
      · exact heq (by simpa only [abs_of_nonneg hi, abs_of_nonneg hj] using habs)
      · exact hneg (by simpa only [abs_of_nonneg hi, abs_of_neg (lt_of_not_ge hj)] using habs)
    · by_cases hj : 0 ≤ D j ω
      · exact hneg (by
          rw [abs_of_neg (lt_of_not_ge hi), abs_of_nonneg hj] at habs
          linarith)
      · exact heq (by
          rw [abs_of_neg (lt_of_not_ge hi), abs_of_neg (lt_of_not_ge hj)] at habs
          linarith)
  have hzeroall : ∀ᵐ ω ∂μ, ∀ i, D i ω ≠ 0 := (ae_all_iff.mpr hnonzero)
  have hpairs : ∀ᵐ ω ∂μ, ∀ i j, i ≠ j → |D i ω| ≠ |D j ω| := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall (fun _ h => (h hij).elim)
    · exact (hpair i j hij).mono (fun _ h _ => h)
  filter_upwards [hzeroall, hpairs] with ω hz hp
  exact ⟨hz, fun i j hij => by
    by_contra hne
    exact hp i j hne hij⟩

/-- A sign choice `S`: the magnitudes indexed by `S` are positive and the
others negative. -/
noncomputable def signedMagnitude {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ S then |x i| else -|x i|

/-- Choosing signs leaves all magnitudes unchanged. -/
theorem abs_signedMagnitude {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) :
    |signedMagnitude x S i| = |x i| := by
  classical
  unfold signedMagnitude
  split_ifs <;> simp

/-- For a nonzero sample, the positive entries are exactly the chosen set. -/
theorem signedMagnitude_pos_iff {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ≠ 0)
    (S : Finset (Fin n)) (i : Fin n) : 0 < signedMagnitude x S i ↔ i ∈ S := by
  classical
  by_cases hi : i ∈ S
  · simp only [signedMagnitude, hi, iff_true]
    exact abs_pos.mpr (hx i)
  · simp [signedMagnitude, hi, not_lt.mpr (neg_nonpos.mpr (abs_nonneg (x i)))]

/-- The signed-rank statistic for a fixed sign choice is a subset sum of
the ranks of the magnitudes. -/
theorem signedRankStatistic_signedMagnitude {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (S : Finset (Fin n)) :
    signedRankStatistic (signedMagnitude x S) = ∑ i ∈ S, sampleRank (fun j => |x j|) i := by
  classical
  have hfilter : Finset.univ.filter (fun i => 0 < signedMagnitude x S i) = S := by
    ext i
    simp [signedMagnitude_pos_iff x hx S i]
  simp only [signedRankStatistic, hfilter, abs_signedMagnitude]

/-- A permutation of the ranks does not change the number of sign choices
with a given signed-rank statistic. This is the orbit-count identity needed
in the probabilistic signed-rank law; it makes no distributional assumption.

Source: F. Wilcoxon, "Individual comparisons by ranking methods",
Biometrics Bull. 1 (1945), 80–83. -/
theorem card_signedRankStatistic_signChoices {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (σ : Equiv.Perm (Fin n))
    (hrank : ∀ i, sampleRank (fun j => |x j|) i = (σ i : ℕ) + 1) (t : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => signedRankStatistic (signedMagnitude x S) = t)).card = subsetSumCount n t := by
  classical
  have hvalue (S : Finset (Fin n)) :
      signedRankStatistic (signedMagnitude x S) =
        ∑ j ∈ S.map σ.toEmbedding, ((j : ℕ) + 1) := by
    rw [signedRankStatistic_signedMagnitude x hx S, Finset.sum_map]
    exact Finset.sum_congr rfl (fun i _ => hrank i)
  unfold subsetSumCount
  apply Finset.card_bij (fun S _ => S.map σ.toEmbedding)
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hvalue S).symm.trans (Finset.mem_filter.mp hS).2⟩
  · intro S _ T _ hST
    exact Finset.map_injective σ.toEmbedding hST
  · intro T hT
    let S := T.map σ.symm.toEmbedding
    have hST : S.map σ.toEmbedding = T := by
      ext i
      simp [S]
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hST⟩
    rw [hvalue S, hST]
    exact (Finset.mem_filter.mp hT).2

/-- The same orbit count when signs are flipped relative to the original
sample rather than chosen relative to positive magnitudes. -/
theorem card_signedRankStatistic_signFlips {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (σ : Equiv.Perm (Fin n))
    (hrank : ∀ i, sampleRank (fun j => |x j|) i = (σ i : ℕ) + 1) (t : ℕ) :
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => signedRankStatistic (coordinateSignFlip S x) = t)).card = subsetSumCount n t := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i
  have hflip (S : Finset (Fin n)) :
      coordinateSignFlip S x = signedMagnitude x (symmDiff S P) := by
    funext i
    by_cases hS : i ∈ S
    · by_cases hxpos : 0 < x i
      · simp [coordinateSignFlip, signedMagnitude, Finset.mem_symmDiff, P, hS, hxpos,
          abs_of_pos hxpos]
      · have hxneg : x i < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) (hx i)
        simp [coordinateSignFlip, signedMagnitude, Finset.mem_symmDiff, P, hS, hxpos,
          abs_of_neg hxneg]
    · by_cases hxpos : 0 < x i
      · simp [coordinateSignFlip, signedMagnitude, Finset.mem_symmDiff, P, hS, hxpos,
          abs_of_pos hxpos]
      · have hxneg : x i < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) (hx i)
        simp [coordinateSignFlip, signedMagnitude, Finset.mem_symmDiff, P, hS, hxpos,
          abs_of_neg hxneg]
  calc
    _ = ((Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => signedRankStatistic (signedMagnitude x S) = t)).card := by
      apply Finset.card_bij (fun S _ => symmDiff S P)
      · intro S hS
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hflip S ▸ (Finset.mem_filter.mp hS).2⟩
      · intro S _ T _ hST
        exact (symmDiff_left_involutive P).injective hST
      · intro T hT
        refine ⟨symmDiff T P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          symmDiff_symmDiff_cancel_right _ _⟩
        rw [hflip, symmDiff_symmDiff_cancel_right]
        exact (Finset.mem_filter.mp hT).2
    _ = _ := card_signedRankStatistic_signChoices x hx σ hrank t

private theorem measurable_signedRankStatistic {n : ℕ} :
    Measurable (@signedRankStatistic n) := by
  classical
  have hrank (i : Fin n) :
      Measurable (fun x : Fin n → ℝ => sampleRank (fun j => |x j|) i) := by
    simp only [sampleRank, Finset.card_filter]
    apply measurable_const.add
    apply Finset.measurable_sum
    intro j _
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (measurable_pi_apply j).abs (measurable_pi_apply i).abs
  unfold signedRankStatistic
  simp_rw [Finset.sum_filter]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
    (hrank i) measurable_const

private theorem exists_rank_perm {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, sampleRank x i = (σ i : ℕ) + 1 := by
  have hlo (i : Fin n) : 1 ≤ sampleRank x i := Nat.le_add_right _ _
  have hhi (i : Fin n) : sampleRank x i ≤ n := by
    have hlt : (Finset.univ.filter (fun j => x j < x i)).card < n := by
      calc
        (Finset.univ.filter (fun j => x j < x i)).card < Finset.univ.card := Finset.card_lt_card
          (Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ i, lt_irrefl _⟩)
        _ = n := by simp
    change 1 + (Finset.univ.filter (fun j => x j < x i)).card ≤ n
    omega
  let r : Fin n → Fin n := fun i => ⟨sampleRank x i - 1, by
    have := hlo i
    have := hhi i
    omega⟩
  have hrinj : Function.Injective r := by
    intro i j hij
    have hval := congrArg Fin.val hij
    have hrank : sampleRank x i = sampleRank x j := by
      change sampleRank x i - 1 = sampleRank x j - 1 at hval
      have := hlo i
      have := hlo j
      omega
    by_contra hne
    rcases lt_or_gt_of_ne (hx.ne hne) with hlt | hlt
    · exact ((MathlibExt.Probability.Statistics.Measurement.sampleRank_lt_sampleRank_iff
        x i j).mpr hlt).ne hrank
    · exact ((MathlibExt.Probability.Statistics.Measurement.sampleRank_lt_sampleRank_iff
        x j i).mpr hlt).ne hrank.symm
  refine ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp hrinj), ?_⟩
  intro i
  simpa only [Equiv.ofBijective_apply, r] using (Nat.sub_add_cancel (hlo i)).symm

private theorem exact_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (D : Fin n → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D μ)
    (hcont : ∀ i, NoAtoms (μ.map (D i)))
    (hsymm : ∀ i, μ.map (D i) = μ.map (fun ω => -D i ω)) (t : ℕ) :
    μ.real {ω | signedRankStatistic (fun i => D i ω) = t} =
      subsetSumCount n t / (2 : ℝ) ^ n := by
  classical
  let E : Finset (Fin n) → Set Ω := fun S =>
    {ω | signedRankStatistic (coordinateSignFlip S (fun i => D i ω)) = t}
  let E₀ : Set Ω := {ω | signedRankStatistic (fun i => D i ω) = t}
  have hvec : Measurable (fun ω i => D i ω) := measurable_pi_iff.mpr hD
  have hflip (S : Finset (Fin n)) :
      Measurable (fun ω => coordinateSignFlip S (fun i => D i ω)) := by
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i ∈ S
    · simpa only [coordinateSignFlip, ite_eq_left hi, Function.comp_def] using
        (measurable_neg.comp (hD i))
    · simpa only [coordinateSignFlip, ite_eq_right hi] using hD i
  have hstat : MeasurableSet {x : Fin n → ℝ | signedRankStatistic x = t} :=
    measurable_signedRankStatistic (measurableSet_singleton t)
  have hE (S : Finset (Fin n)) : MeasurableSet (E S) := hstat.preimage (hflip S)
  have hmass (S : Finset (Fin n)) : μ (E S) = μ E₀ := by
    have heq := congrArg
      (fun ν : Measure (Fin n → ℝ) => ν {x | signedRankStatistic x = t})
      (map_coordinateSignFlip_eq μ D hD hind hsymm S)
    simpa only [Measure.map_apply (hflip S) hstat, Measure.map_apply hvec hstat,
      Set.preimage_ofPred_eq, E, E₀] using heq
  have hpoint : ∀ᵐ ω ∂μ,
      (∑ S : Finset (Fin n), (E S).indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω) = subsetSumCount n t := by
    filter_upwards [ae_nonzero_abs_injective μ D hD hind hcont hsymm] with ω hω
    obtain ⟨σ, hrank⟩ := exists_rank_perm (fun i => |D i ω|) hω.2
    have hc := card_signedRankStatistic_signFlips (fun i => D i ω) hω.1 σ hrank t
    have hnat : ∑ S : Finset (Fin n),
        (if signedRankStatistic (coordinateSignFlip S (fun i => D i ω)) = t then 1 else 0) =
          subsetSumCount n t := by
      rw [← Finset.card_filter]
      exact hc
    simp only [Set.indicator_apply, E, Set.mem_ofPred_eq]
    exact_mod_cast hnat
  have hint : (∑ S : Finset (Fin n), μ (E S)) = (subsetSumCount n t : ℝ≥0∞) := by
    calc
      _ = ∫⁻ ω, ∑ S : Finset (Fin n), (E S).indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω ∂μ := by
        rw [lintegral_finsetSum Finset.univ
          (f := fun S ω => (E S).indicator (fun _ : Ω => (1 : ℝ≥0∞)) ω)
          (fun S _ => measurable_const.indicator (hE S))]
        simp only [lintegral_indicator_fun_one (hE _)]
      _ = ∫⁻ _ω, (subsetSumCount n t : ℝ≥0∞) ∂μ := lintegral_congr_ae hpoint
      _ = _ := by simp
  have htotal : (2 : ℝ≥0∞) ^ n * μ E₀ = (subsetSumCount n t : ℝ≥0∞) := by
    simpa only [hmass, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using hint
  have hreal := congrArg ENNReal.toReal htotal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] at hreal
  apply (eq_div_iff (show (2 : ℝ) ^ n ≠ 0 by positivity)).mpr
  simpa only [measureReal_def, E₀, mul_comm] using hreal

end MathlibExt.Probability.Statistics.WilcoxonSignOrbit

namespace WantedExt.Probability.Statistics.WilcoxonSignedRankWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics

/-- **Exact null law of the signed-rank statistic.** Let `μ` be a probability
measure and `D_1, …, D_n : Ω → ℝ` independent measurable random variables, each with a law that
has no atoms and is symmetric about `0` (the law of `D_i` equals the law of `-D_i`). Then for
every `t`, `P(W⁺ = t) = c_n(t) / 2ⁿ`.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945) 80–83;
the continuous symmetric null generalizes its normal null. -/
public theorem measureReal_signedRankStatistic_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (D : Fin n → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D μ) (hcont : ∀ i, NoAtoms (μ.map (D i)))
    (hsymm : ∀ i, μ.map (D i) = μ.map (fun ω => -D i ω)) (t : ℕ) :
    μ.real {ω | signedRankStatistic (fun i => D i ω) = t} =
      WilcoxonSubsetSumMoments.subsetSumCount n t / (2 : ℝ) ^ n := by
  exact MathlibExt.Probability.Statistics.WilcoxonSignOrbit.exact_law μ D hD hind hcont hsymm t

end WantedExt.Probability.Statistics.WilcoxonSignedRankWanted
