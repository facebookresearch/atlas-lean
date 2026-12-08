/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Principal-component aggregation of polygenic scores

This module proves `WantedExt.Biology.PRSPCAWanted.prsPC1_representation_and_testing`:
the PRS-PC1 projection is an affine polygenic score; given an association test that is
calibrated for each fixed score, the single PC1 test controls type I error; under more
than one independent uniform null p-value selecting the smallest one inflates the error
at every level strictly between 0 and 1, and under a
permutation-invariant null law exhaustive permutation calibration restores control. It holds
the definitions `standardizedScores`, `IsFirstPC`, `bestPValue` and `permutationPValue`,
moved here with the proof.

Source: B. J. Coombes, A. Ploner, S. E. Bergen et al., "A principal component approach to
improve association testing with polygenic risk scores", Genetic Epidemiology 44 (2020),
Methods, "Polygenic risk scores" and "PRS-PCA approach" (authors' preprint version),
https://doi.org/10.1002/gepi.22339, PMCID PMC7722089.
-/

@[expose] public section

namespace WantedExt.Biology.PRSPCAWanted

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

/-- The matrix of columnwise standardized polygenic scores. -/
noncomputable def standardizedScores {N K : ℕ} (S : Matrix (Fin N) (Fin K) ℝ)
    (μ σ : Fin K → ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  fun i k => (S i k - μ k) / σ k

/-- A unit loading maximizing the sum of squared projections of a centered score matrix.
Ties between leading principal components are permitted. -/
def IsFirstPC {N K : ℕ} (Z : Matrix (Fin N) (Fin K) ℝ) (w : Fin K → ℝ) : Prop :=
  (∑ k, w k ^ 2) = 1 ∧
    IsMaxOn (fun v : Fin K → ℝ => ∑ i, (Z *ᵥ v) i ^ 2)
      {v | (∑ k, v k ^ 2) = 1} w

/-- The smallest association p-value across the settings, with selection repeated on `y`. -/
noncomputable def bestPValue {N K : ℕ} (hK : 0 < K)
    (Z : Matrix (Fin N) (Fin K) ℝ)
    (test : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (y : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun k : Fin K => test (fun i => Z i k) y)

/-- The exhaustive permutation p-value for the selected minimum p-value.
All phenotype permutations, including the identity, are counted; ties are included. -/
noncomputable def permutationPValue {N K : ℕ} (hK : 0 < K)
    (Z : Matrix (Fin N) (Fin K) ℝ)
    (test : (Fin N → ℝ) → (Fin N → ℝ) → ℝ) (y : Fin N → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
    bestPValue hK Z test (fun i => y (π i)) ≤ bestPValue hK Z test y).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin N))

/-- The PRS-PC1 projection is an affine polygenic score: expanding the standardization
and `S = G β` gives SNP weights `∑ k, w k * β j k / σ k` and centering offset
`-∑ k, w k * μ k / σ k`. -/
private theorem repEq (N J K : ℕ) (G : Matrix (Fin N) (Fin J) (Fin 3))
    (β : Matrix (Fin J) (Fin K) ℝ) (S : Matrix (Fin N) (Fin K) ℝ)
    (hS : S = Matrix.of (fun i j => ((G i j).val : ℝ)) * β) (μ σ : Fin K → ℝ)
    (w : Fin K → ℝ) :
    ∀ i, ((standardizedScores S μ σ) *ᵥ w) i =
      (∑ j, ((G i j).val : ℝ) * (∑ k, w k * β j k / σ k)) -
        ∑ k, w k * μ k / σ k := by
  have hterm : ∀ (A M W s : ℝ), ((A - M) / s) * W = A * W / s - M * W / s := by
    intro A M W s
    rw [div_mul_eq_mul_div, sub_mul, sub_div]
  have hterm2 : ∀ (C B W s : ℝ), (C * B * W) / s = C * (W * B / s) := by
    intro C B W s
    simp only [div_eq_mul_inv]
    ring
  have hSik : ∀ (i : Fin N) (k : Fin K),
      S i k = ∑ j, ((G i j).val : ℝ) * β j k := by
    intro i k
    rw [hS]
    simp [Matrix.mul_apply, Matrix.of_apply]
  intro i
  simp only [standardizedScores, Matrix.mulVec, dotProduct, hSik]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp_rw [Finset.sum_mul, Finset.sum_div, hterm2, Finset.mul_sum]
    exact Finset.sum_comm
  · apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (μ k) (w k)]

/-- Selecting the smallest of `K > 1` independent uniform null p-values inflates type I
error: for each `α` with `0 < α < 1`, the minimum is at most `α` with probability
`1 - (1 - α) ^ K > α`. -/
private theorem selectionEq (N K : ℕ) (ν : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν]
    (Z : Matrix (Fin N) (Fin K) ℝ) (test : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (htest : ∀ s, Measurable (test s)) (hK : 0 < K) (h1K : 1 < K)
    (hunif : ∀ k, HasLaw (test (fun i => Z i k)) (volume.restrict (Set.Icc (0 : ℝ) 1)) ν)
    (hindep : iIndepFun (fun k => test (fun i => Z i k)) ν)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ν.real {y | bestPValue hK Z test y ≤ α} = 1 - (1 - α) ^ K ∧
      α < ν.real {y | bestPValue hK Z test y ≤ α} := by
  classical
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2
  set T : Fin K → (Fin N → ℝ) → ℝ := fun k => test (fun i => Z i k) with hT
  have hTk : ∀ k, Measurable (T k) := fun k => by rw [hT]; exact htest _
  have htail : ∀ k, ν.real {y | α < T k y} = 1 - α := by
    intro k
    have h1 : ν.real {y | α < T k y} =
        (volume.restrict (Set.Icc (0 : ℝ) 1)).real {x | α < x} :=
      (hunif k).measureReal_eq measurableSet_Ioi
    rw [h1]
    have h2 : {x : ℝ | α < x} ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc α 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨hax, -, hx1⟩
        exact ⟨hax, hx1⟩
      · rintro ⟨hax, hx1⟩
        exact ⟨hax, (hα0.trans hax).le, hx1⟩
    have h3 : volume.restrict (Set.Icc (0 : ℝ) 1) {x | α < x} =
        volume ({x | α < x} ∩ Set.Icc (0 : ℝ) 1) :=
      Measure.restrict_apply measurableSet_Ioi
    have h4 : ((volume.restrict (Set.Icc (0 : ℝ) 1)) {x | α < x}).toReal =
        (volume (Set.Ioc α 1)).toReal := by rw [h3, h2]
    have h5 : (volume.restrict (Set.Icc (0 : ℝ) 1)).real {x | α < x} =
        volume.real (Set.Ioc α 1) := h4
    rw [h5, Real.volume_real_Ioc_of_le hα1.le]
  have hle : ∀ y, (bestPValue hK Z test y ≤ α) ↔ ∃ k, T k y ≤ α := by
    intro y
    have h2 : ∀ H : Finset.univ.Nonempty,
        (Finset.univ.inf' H (fun k => T k y) ≤ α) ↔ ∃ k, T k y ≤ α := by
      intro H
      rw [Finset.inf'_le_iff]
      simp only [Finset.mem_univ, true_and]
    exact h2 _
  have hSeq : {y | bestPValue hK Z test y ≤ α} = (⋂ k, {y | α < T k y})ᶜ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter]
    rw [hle y]
    constructor
    · rintro ⟨k, hk⟩ h
      exact (not_lt.2 hk) (h k)
    · intro h
      rw [not_forall] at h
      obtain ⟨k, hk⟩ := h
      exact ⟨k, not_lt.1 hk⟩
  have hmeas : ∀ k, MeasurableSet ({y | α < T k y} : Set (Fin N → ℝ)) :=
    fun k => measurableSet_Ioi.preimage (hTk k)
  have hindep_eq : ν.real (⋂ k, {y | α < T k y}) = ∏ _ : Fin K, (1 - α) := by
    have h := hindep.measure_inter_preimage_eq_mul (Finset.univ)
      (sets := fun _ => Set.Ioi α) (fun k _ => measurableSet_Ioi)
    simp only [Finset.mem_univ, Set.iInter_true] at h
    have h6 : ∀ k, (T k ⁻¹' Set.Ioi α) = {y | α < T k y} := fun k => rfl
    simp only [h6] at h
    have h7 : (ν (⋂ k, {y | α < T k y})).toReal =
        (∏ k, ν {y | α < T k y}).toReal := by rw [h]
    have h8 : (∏ k, ν {y | α < T k y}).toReal = ∏ k, (ν {y | α < T k y}).toReal := by
      rw [ENNReal.toReal_prod]
    have h9 : (∏ k, ν {y | α < T k y}).toReal = ∏ _ : Fin K, (1 - α) := by
      rw [h8]
      apply Finset.prod_congr rfl
      intro k _
      exact htail k
    have h10 : ν.real (⋂ k, {y | α < T k y}) = (∏ _ : Fin K, (1 - α)) := by
      have hreal : ν.real (⋂ k, {y | α < T k y}) =
          (ν (⋂ k, {y | α < T k y})).toReal := rfl
      rw [hreal, h7, h9]
    exact h10
  have hprod : (∏ _ : Fin K, (1 - α)) = (1 - α) ^ K := by
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcompl : ν.real {y | bestPValue hK Z test y ≤ α} = 1 - (1 - α) ^ K := by
    rw [hSeq, measureReal_compl]
    · rw [hindep_eq, hprod, probReal_univ]
    · exact MeasurableSet.iInter hmeas
  refine ⟨hcompl, ?_⟩
  have hpow : (1 - α) ^ K < 1 - α := by
    have h := pow_lt_pow_right_of_lt_one₀ (show (0 : ℝ) < 1 - α by linarith)
      (show (1 : ℝ) - α < 1 by linarith) (show 1 < K by exact h1K)
    simpa using h
  rw [hcompl]
  linarith

open scoped Classical in
/-- For values `v` on the permutations and `0 ≤ c`, at most `c` permutations `σ` can satisfy
`#{τ | v τ ≤ v σ} ≤ c`: among those, one maximizing `v` sees all the others below it. -/
private theorem permCountLe (N : ℕ) (v : Equiv.Perm (Fin N) → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    ((Finset.univ.filter (fun σ =>
      ((Finset.univ.filter (fun τ => v τ ≤ v σ)).card : ℝ) ≤ c)).card : ℝ) ≤ c := by
  classical
  set S := Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
    ((Finset.univ.filter (fun τ => v τ ≤ v σ)).card : ℝ) ≤ c) with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact hc
  · obtain ⟨σstar, hσstar, hmax⟩ := Finset.exists_max_image S v hSne
    have hsub : S ⊆ Finset.univ.filter (fun τ => v τ ≤ v σstar) := by
      intro σ hσ
      have hle := hmax σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hle
    have hcard : S.card ≤ (Finset.univ.filter (fun τ => v τ ≤ v σstar)).card :=
      Finset.card_le_card hsub
    have hmem : ((Finset.univ.filter (fun τ => v τ ≤ v σstar)).card : ℝ) ≤ c := by
      have hmem' := hσstar
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
      exact hmem'
    calc (S.card : ℝ) ≤ ((Finset.univ.filter (fun τ => v τ ≤ v σstar)).card : ℝ) :=
            Nat.cast_le.mpr hcard
      _ ≤ c := hmem

open scoped Classical in
/-- Reindexing a permutation count by left multiplication: counting `τ` with
`B (y ∘ σ ∘ τ) ≤ B₀` is counting `τ` with `B (y ∘ τ) ≤ B₀`. -/
private theorem permReindex (N : ℕ) (B : (Fin N → ℝ) → ℝ) (y : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) =>
      B (fun i => y (σ (τ i))) ≤ B (fun i => y (σ i)))).card =
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin N) =>
        B (fun i => y (τ i)) ≤ B (fun i => y (σ i)))).card := by
  classical
  have hmul : ∀ τ : Equiv.Perm (Fin N),
      (fun i => y (σ (τ i))) = (fun i => y ((σ * τ) i)) := by
    intro τ
    funext i
    rfl
  apply Finset.card_bij (fun τ _ => σ * τ)
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rwa [hmul τ] at hτ
  · intro τ₁ _ τ₂ _ h
    exact mul_left_cancel h
  · intro τ' hτ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
    refine ⟨σ⁻¹ * τ', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmul (σ⁻¹ * τ'), mul_inv_cancel_left σ τ']
      exact hτ'
    · exact mul_inv_cancel_left σ τ'

/-- The permutation p-value rejection set is measurable: a count bound unfolds into finite
unions and intersections of comparisons of fixed setting statistics. -/
private theorem permMeasSet (N K : ℕ) (Z : Matrix (Fin N) (Fin K) ℝ)
    (test : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (htest : ∀ s, Measurable (test s)) (hK : 0 < K) (α : ℝ) :
    MeasurableSet {y | permutationPValue hK Z test y ≤ α} := by
  classical
  have hMpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) := by
    have hne : Nonempty (Equiv.Perm (Fin N)) := ⟨1⟩
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  have hlt : ∀ (y : Fin N → ℝ) (π : Equiv.Perm (Fin N)),
      (bestPValue hK Z test y < bestPValue hK Z test (fun i => y (π i))) ↔
      ∃ j, ∀ k, test (fun i => Z i j) y < test (fun i => Z i k) (fun i => y (π i)) := by
    intro y π
    have h2 : ∀ H1 H2 : Finset.univ.Nonempty,
        (Finset.univ.inf' H1 (fun k => test (fun i => Z i k) y) <
          Finset.univ.inf' H2 (fun k => test (fun i => Z i k) (fun i => y (π i)))) ↔
        ∃ j, ∀ k, test (fun i => Z i j) y < test (fun i => Z i k) (fun i => y (π i)) := by
      intro H1 H2
      rw [Finset.inf'_lt_iff]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, fun k => ?_⟩
        rw [Finset.lt_inf'_iff] at hj
        exact hj k (Finset.mem_univ k)
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        rw [Finset.lt_inf'_iff]
        intro k _
        exact hj k
    exact h2 _ _
  have hEmeas : ∀ π : Equiv.Perm (Fin N),
      MeasurableSet {y | bestPValue hK Z test y <
        bestPValue hK Z test (fun i => y (π i))} := by
    intro π
    have hact : Measurable (fun y : Fin N → ℝ => fun i => y (π i)) :=
      Measurable.of_eval fun i => measurable_pi_apply (π i)
    have hbase : ∀ j k : Fin K, MeasurableSet
        {y : Fin N → ℝ | test (fun i => Z i j) y <
          test (fun i => Z i k) (fun i => y (π i))} :=
      fun j k => measurableSet_lt (htest _) ((htest _).comp hact)
    have hE : {y | bestPValue hK Z test y <
        bestPValue hK Z test (fun i => y (π i))} =
        ⋃ j, ⋂ k, {y : Fin N → ℝ | test (fun i => Z i j) y <
          test (fun i => Z i k) (fun i => y (π i))} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      exact hlt y π
    rw [hE]
    exact MeasurableSet.iUnion (fun j => MeasurableSet.iInter (fun k => hbase j k))
  have hiff : ∀ y, (permutationPValue hK Z test y ≤ α) ↔
      (∀ u : Finset (Equiv.Perm (Fin N)), α * Fintype.card (Equiv.Perm (Fin N)) < (u.card : ℝ) →
        ∃ π ∈ u, bestPValue hK Z test y < bestPValue hK Z test (fun i => y (π i))) := by
    intro y
    simp only [permutationPValue, div_le_iff₀ hMpos]
    constructor
    · intro hle u hu
      by_contra hcon
      simp only [not_exists, not_and, not_lt] at hcon
      have hsub : u ⊆ Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
          bestPValue hK Z test (fun i => y (π i)) ≤ bestPValue hK Z test y) := by
        intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hcon π hπ
      have hle2 : (u.card : ℝ) ≤ ((Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
          bestPValue hK Z test (fun i => y (π i)) ≤ bestPValue hK Z test y)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hle3 : (u.card : ℝ) ≤ α * Fintype.card (Equiv.Perm (Fin N)) := hle2.trans hle
      exact (not_lt_of_ge hle3) hu
    · intro h
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨π, hπu, hneg⟩ := h (Finset.univ.filter (fun π : Equiv.Perm (Fin N) =>
        bestPValue hK Z test (fun i => y (π i)) ≤ bestPValue hK Z test y)) hcon
      have hP : bestPValue hK Z test (fun i => y (π i)) ≤ bestPValue hK Z test y := by
        simpa [Finset.mem_filter] using hπu
      exact (not_lt_of_ge hP) hneg
  have hSeq : {y | permutationPValue hK Z test y ≤ α} =
      ⋂ u ∈ Finset.univ.filter (fun u : Finset (Equiv.Perm (Fin N)) =>
        α * Fintype.card (Equiv.Perm (Fin N)) < (u.card : ℝ)),
        ⋃ π ∈ u, {y | bestPValue hK Z test y <
          bestPValue hK Z test (fun i => y (π i))} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hiff y]
  rw [hSeq]
  exact Finset.measurableSet_biInter _ (fun u _ =>
    Finset.measurableSet_biUnion u (fun π _ => hEmeas π))

/-- Under a permutation-invariant null law, exhaustive permutation calibration of the
selected minimum p-value controls type I error: averaging over the phenotype permutations
and counting, for each phenotype, how many phenotype permutations reject. -/
private theorem permutationBound (N K : ℕ) (ν : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν]
    (Z : Matrix (Fin N) (Fin K) ℝ) (test : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (htest : ∀ s, Measurable (test s)) (hK : 0 < K)
    (hmp : ∀ π : Equiv.Perm (Fin N), MeasurePreserving (fun y i => y (π i)) ν ν)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ν {y | permutationPValue hK Z test y ≤ α} ≤ ENNReal.ofReal α := by
  classical
  have hα0 : 0 ≤ α := hα.1
  have hMpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) := by
    have hne : Nonempty (Equiv.Perm (Fin N)) := ⟨1⟩
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  have hSα : MeasurableSet {y | permutationPValue hK Z test y ≤ α} :=
    permMeasSet N K Z test htest hK α
  set A : Equiv.Perm (Fin N) → Set (Fin N → ℝ) :=
    fun σ => (fun y i => y (σ i)) ⁻¹' {y | permutationPValue hK Z test y ≤ α} with hA
  have hAmeas : ∀ σ, MeasurableSet (A σ) := by
    intro σ
    simp only [hA]
    exact MeasurableSet.preimage hSα (MeasurePreserving.measurable (hmp σ))
  have hAeq : ∀ σ, ν.real (A σ) = ν.real {y | permutationPValue hK Z test y ≤ α} := by
    intro σ
    have h := MeasurePreserving.measureReal_preimage (hmp σ) hSα.nullMeasurableSet
    rw [hA]
    exact h
  have hsum : ∑ σ, ν.real (A σ) = ∫ y, (∑ σ, (A σ).indicator 1 y) ∂ν := by
    have h1 : ∀ σ : Equiv.Perm (Fin N), ν.real (A σ) = ∫ y, (A σ).indicator 1 y ∂ν :=
      fun σ => (integral_indicator_one (hAmeas σ)).symm
    calc ∑ σ, ν.real (A σ) = ∑ σ, ∫ y, (A σ).indicator 1 y ∂ν :=
            Finset.sum_congr rfl (fun σ _ => h1 σ)
      _ = ∫ y, (∑ σ, (A σ).indicator 1 y) ∂ν :=
          (integral_finsetSum _ (fun σ _ =>
            Integrable.indicator (integrable_const (1 : ℝ)) (hAmeas σ))).symm
  have hcard : ∀ y, (∑ σ, (A σ).indicator 1 y) =
      ((Finset.univ.filter (fun σ => y ∈ A σ)).card : ℝ) := by
    intro y
    have hind : ∀ σ : Equiv.Perm (Fin N), (A σ).indicator 1 y =
        (if y ∈ A σ then (1 : ℝ) else 0) := by
      intro σ
      by_cases h : y ∈ A σ
      · simp [h]
      · simp [h]
    simp_rw [hind]
    rw [Finset.sum_boole]
  have hmem : ∀ (y : Fin N → ℝ) (σ : Equiv.Perm (Fin N)), (y ∈ A σ) ↔
      permutationPValue hK Z test (fun i => y (σ i)) ≤ α := by
    intro y σ
    simp only [hA, Set.mem_preimage, Set.mem_ofPred_eq]
  have hpoint : ∀ y, (∑ σ, (A σ).indicator 1 y) ≤
      α * Fintype.card (Equiv.Perm (Fin N)) := by
    intro y
    rw [hcard y]
    have hfilter : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => y ∈ A σ) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin N) =>
          (((Finset.univ.filter (fun τ : Equiv.Perm (Fin N) =>
            bestPValue hK Z test (fun i => y (τ i)) ≤
              bestPValue hK Z test (fun i => y (σ i)))).card : ℝ) ≤
            α * Fintype.card (Equiv.Perm (Fin N)))) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hmem y σ]
      have hpunfold : permutationPValue hK Z test (fun i => y (σ i)) =
          (((Finset.univ.filter (fun τ : Equiv.Perm (Fin N) =>
            bestPValue hK Z test (fun i => y (σ (τ i))) ≤
              bestPValue hK Z test (fun i => y (σ i)))).card : ℝ) /
            Fintype.card (Equiv.Perm (Fin N))) := rfl
      rw [hpunfold, div_le_iff₀ hMpos]
      have hre := permReindex N (bestPValue hK Z test) y σ
      rw [hre]
    rw [hfilter]
    exact permCountLe N (fun τ => bestPValue hK Z test (fun i => y (τ i)))
      (α * Fintype.card (Equiv.Perm (Fin N)))
      (mul_nonneg hα0 (le_of_lt hMpos))
  have hint : (∫ y, (∑ σ, (A σ).indicator 1 y) ∂ν) ≤
      α * Fintype.card (Equiv.Perm (Fin N)) := by
    have hgint : Integrable (fun y => ∑ σ, (A σ).indicator 1 y) ν :=
      integrable_finsetSum _ (fun σ _ =>
        Integrable.indicator (integrable_const (1 : ℝ)) (hAmeas σ))
    have hcint : Integrable (fun _ : Fin N → ℝ => α * Fintype.card (Equiv.Perm (Fin N))) ν :=
      integrable_const _
    have h := integral_mono hgint hcint hpoint
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  have hsum2 : (∑ σ : Equiv.Perm (Fin N), ν.real (A σ)) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
        ν.real {y | permutationPValue hK Z test y ≤ α} := by
    simp [hAeq]
  have hnavg : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
      ν.real {y | permutationPValue hK Z test y ≤ α} ≤
      α * Fintype.card (Equiv.Perm (Fin N)) := by
    rw [← hsum2, hsum]
    exact hint
  have hle : ν.real {y | permutationPValue hK Z test y ≤ α} ≤ α := by
    rw [mul_comm α ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))] at hnavg
    exact le_of_mul_le_mul_left hnavg hMpos
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hα0]
  exact hle

/-- **PRS-PCA.** Pruning and thresholding retain the source-GWAS estimate at each surviving
SNP and assign zero otherwise. Standardize each resulting PRS using its sample mean and
sample standard deviation (denominator `N - 1`), assumed positive, and choose a unit first
principal-component loading from that matrix alone. Its projection is an affine polygenic
score with SNP weights `∑ k, w k * β j k / σ k` and centering offset
`-∑ k, w k * μ k / σ k`.

The source estimates, clumping decisions, thresholds and target genotypes are fixed here;
only the target phenotype is random under the null law `ν`. Thus `choose` has no phenotype
argument, including for tie-breaking. Given a measurable, calibrated association test for
each fixed score, the single PRS-PC1 test controls type I error at the nominal level,
without a correction over the settings. This does not assert calibration for arbitrary tests.

Selecting the smallest setting p-value can inflate type I error: with more than one
independent uniform null p-value, its rejection probability at each level α with 0 < α < 1 is
`1 - (1 - α) ^ K > α`.
This is an exact instance of the selection problem, not an independence assumption on PRS
settings in general; identical settings need not cause strict inflation. Under a
permutation-invariant null phenotype law, exhaustive permutation calibration that repeats
the selection controls type I error, including dependent settings and ties.

Source: B. J. Coombes, A. Ploner, S. E. Bergen et al., "A principal component approach to
improve association testing with polygenic risk scores", Genetic Epidemiology 44 (2020),
Methods, "Polygenic risk scores" and "PRS-PCA approach" (authors' preprint version),
https://doi.org/10.1002/gepi.22339, PMCID PMC7722089.
The imported `GenomicPrediction.PRSModel.accuracySq` retains its ratio-of-expectations
meaning; this finite-sample PCA transformation introduces no new accuracy definition. -/
public theorem prsPC1_representation_and_testing
    (N J K : ℕ) (hN : 2 ≤ N) (hK : 0 < K)
    (G : Matrix (Fin N) (Fin J) (Fin 3))
    (βHat p : Fin J → ℝ) (threshold : Fin K → ℝ)
    (retained : Fin J → Fin K → Bool) (β : Matrix (Fin J) (Fin K) ℝ)
    (hβ : ∀ j k, β j k =
      if retained j k = true ∧ p j ≤ threshold k then βHat j else 0)
    (S : Matrix (Fin N) (Fin K) ℝ)
    (hS : S = Matrix.of (fun i j => ((G i j).val : ℝ)) * β)
    (μ σ : Fin K → ℝ)
    (hμ : ∀ k, μ k = Finset.univ.expect (fun i => S i k))
    (hσ : ∀ k, σ k = Real.sqrt ((∑ i, (S i k - μ k) ^ 2) / ((N : ℝ) - 1)))
    (hσpos : ∀ k, 0 < σ k)
    (choose : Matrix (Fin N) (Fin K) ℝ → Fin K → ℝ)
    (hpc : IsFirstPC (standardizedScores S μ σ) (choose (standardizedScores S μ σ)))
    (ν : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν]
    (test : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (htest : ∀ s, Measurable (test s))
    (hcal : ∀ s α, α ∈ Set.Icc (0 : ℝ) 1 →
      ν {y | test s y ≤ α} ≤ ENNReal.ofReal α) :
    let Z := standardizedScores S μ σ
    let w := choose Z
    (∀ i, (Z *ᵥ w) i =
      (∑ j, ((G i j).val : ℝ) * (∑ k, w k * β j k / σ k)) -
        ∑ k, w k * μ k / σ k) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      ν {y | test (Z *ᵥ w) y ≤ α} ≤ ENNReal.ofReal α) ∧
    ((1 < K ∧
        (∀ k, HasLaw (test (fun i => Z i k))
          (volume.restrict (Set.Icc (0 : ℝ) 1)) ν) ∧
        iIndepFun (fun k => test (fun i => Z i k)) ν) →
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ν.real {y | bestPValue hK Z test y ≤ α} = 1 - (1 - α) ^ K ∧
          α < ν.real {y | bestPValue hK Z test y ≤ α}) ∧
    ((∀ π : Equiv.Perm (Fin N),
        MeasurePreserving (fun y i => y (π i)) ν ν) →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ν {y | permutationPValue hK Z test y ≤ α} ≤ ENNReal.ofReal α)
    := by
  have _hN := hN
  have _hβ := hβ
  have _hμ := hμ
  have _hσ := hσ
  have _hσpos := hσpos
  have _hpc := hpc
  refine ⟨?rep, ?cal, ?sel, ?perm⟩
  · exact fun i => repEq N J K G β S hS μ σ (choose (standardizedScores S μ σ)) i
  · exact fun α hα => hcal _ _ hα
  · rintro ⟨h1K, hunif, hindep⟩ α hα
    exact selectionEq N K ν (standardizedScores S μ σ) test htest hK h1K hunif hindep α hα
  · intro hmp α hα
    exact permutationBound N K ν (standardizedScores S μ σ) test htest hK hmp α hα

end WantedExt.Biology.PRSPCAWanted
