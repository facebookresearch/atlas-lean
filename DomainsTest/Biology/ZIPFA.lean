/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ZIPFA

/-!
# Tests for ZIPFA normalization and alternating EM fitting

A concrete `2 × 2` instance of
`WantedExt.Biology.Omics.ZIPFAWanted.zipfa_model_and_fitting`: the count array has a zero
cell and positive row totals `2` and `4` (an even number of rows, so the median averages the
two middle totals), one factor, unit shape and library sizes given by the row totals divided
by the median. The file instantiates the offset clause and every per-cell identity (the
log-rate, log-mean and log-odds forms, the `1 / (1 + λ ^ τ)` form at a zero and a positive
count, the mixture law and the zero-mass identity), the strict antitonicity, the product
law, the count-law mass formula and the masked-likelihood equality; derives the
positive-count cell mass from the count-law mass; checks the block maximizer clause on the
empty cell set and on the nonempty set `{(0, 0), (1, 0)}`; checks bounds and convergence
along the constant path on all cells; checks offset preservation, monotonicity, bounds and
convergence along a parameter-changing alternating EM path on `{(0, 0), (1, 0)}`, covering
zero and positive counts; and checks the same fitting conclusions along a shape-changing
path on `{(1, 0)}` whose masked likelihood strictly increases at the first step.
-/

public section

set_option autoImplicit false

namespace DomainsTest.Biology.ZIPFA

open Domains.Biology.Omics.ZIPFA
open WantedExt.Biology.Omics.ZIPFAWanted
open Real Filter
open scoped ENNReal NNReal Topology
open ProbabilityTheory (zipMeasure_real_singleton)
open MathlibExt.Probability.MedianOfMeans (sampleMedian)
open MathlibExt.Probability.Statistics.PoissonLikelihood (poissonLik)

/-- A `2 × 2` count array with a zero cell and row totals `2` and `4`. -/
def Atest : Fin 2 × Fin 2 → ℕ := fun c => 2 * c.2.val + c.1.val

theorem Atest_row_zero : ∑ j, Atest (0, j) = 2 := by
  rw [Fin.sum_univ_two]
  decide

theorem Atest_row_one : ∑ j, Atest (1, j) = 4 := by
  rw [Fin.sum_univ_two]
  decide

theorem Atest_pos : ∀ i, 0 < ∑ j, Atest (i, j) := by
  intro i
  fin_cases i <;> rw [Fin.sum_univ_two] <;> decide

theorem Atest_median_pos : 0 < libraryMedian Atest := by
  have hmem0 : ((∑ j, Atest (0, j) : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) 6 := by
    rw [Atest_row_zero]
    refine ⟨?_, ?_⟩ <;> norm_num
  have hmem1 : ((∑ j, Atest (1, j) : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) 6 := by
    rw [Atest_row_one]
    refine ⟨?_, ?_⟩ <;> norm_num
  have hup : sampleMedian (fun i => ((∑ j, Atest (i, j) : ℕ) : ℝ)) ∈ Set.Icc (1 : ℝ) 6 := by
    apply MathlibExt.Probability.MedianOfMeans.sampleMedian_mem_Icc
    have hempty : Finset.filter
        (fun i => ((∑ j, Atest (i, j) : ℕ) : ℝ) ∉ Set.Icc (1 : ℝ) 6) Finset.univ = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hcon => by
        fin_cases i
        · exact hcon hmem0
        · exact hcon hmem1
    simp only [hempty, Finset.card_empty, mul_zero]
    decide
  have hmem0' : -((∑ j, Atest (0, j) : ℕ) : ℝ) ∈ Set.Icc (-6 : ℝ) (-1) := by
    rw [Atest_row_zero]
    refine ⟨?_, ?_⟩ <;> norm_num
  have hmem1' : -((∑ j, Atest (1, j) : ℕ) : ℝ) ∈ Set.Icc (-6 : ℝ) (-1) := by
    rw [Atest_row_one]
    refine ⟨?_, ?_⟩ <;> norm_num
  have hlow : sampleMedian (fun i => -((∑ j, Atest (i, j) : ℕ) : ℝ)) ∈
      Set.Icc (-6 : ℝ) (-1) := by
    apply MathlibExt.Probability.MedianOfMeans.sampleMedian_mem_Icc
    have hempty : Finset.filter
        (fun i => -((∑ j, Atest (i, j) : ℕ) : ℝ) ∉ Set.Icc (-6 : ℝ) (-1))
        Finset.univ = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hcon => by
        fin_cases i
        · exact hcon hmem0'
        · exact hcon hmem1'
    simp only [hempty, Finset.card_empty, mul_zero]
    decide
  have h1 := hup.1
  have h2 := hlow.2
  simp only [libraryMedian]
  linarith

/-- Concrete ZIPFA parameters on the test array, with normalized library sizes. -/
noncomputable def Ptest : Parameters 2 2 1 where
  scores := fun i _ => (i.val : ℝ) + 1
  loadings := fun j _ => (j.val : ℝ) + 1
  offset := fun i =>
    ⟨((∑ j, Atest (i, j) : ℕ) : ℝ) / libraryMedian Atest,
      (div_pos (Nat.cast_pos.mpr (Atest_pos i)) Atest_median_pos).le⟩
  offset_pos := fun i => by
    have h : (0 : ℝ) < ((∑ j, Atest (i, j) : ℕ) : ℝ) / libraryMedian Atest :=
      div_pos (Nat.cast_pos.mpr (Atest_pos i)) Atest_median_pos
    exact h
  shape := 1
  shape_pos := by norm_num
  dimension_lt := by decide

theorem Ptest_offset : ∀ i, (Ptest.offset i : ℝ) =
    ((∑ j, Atest (i, j) : ℕ) : ℝ) / libraryMedian Atest := fun _ => rfl

theorem median_pos_test : 0 < libraryMedian Atest :=
  (zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).1

theorem offset_clause_test (i : Fin 2) :
    0 < (Ptest.offset i : ℝ) ∧ exp (log (Ptest.offset i : ℝ)) = Ptest.offset i :=
  (zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.1 i

theorem zero_cell_zeroProb : (Ptest.zeroProb 0 0 : ℝ) =
    1 / (1 + exp (Ptest.logRate 0 0) ^ Ptest.shape) :=
  ((zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.1 0 0).2.2.2.1

theorem zero_cell_mass : (Ptest.cellLaw 0 0).real {0} = (Ptest.zeroProb 0 0 : ℝ) +
    (1 - (Ptest.zeroProb 0 0 : ℝ)) * exp (-(Ptest.mean 0 0 : ℝ)) :=
  ((zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.1 0 0).2.2.2.2.2

theorem pos_cell_zeroProb : (Ptest.zeroProb 1 1 : ℝ) =
    1 / (1 + exp (Ptest.logRate 1 1) ^ Ptest.shape) :=
  ((zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.1 1 1).2.2.2.1

theorem logRate_test : log (exp (Ptest.logRate 0 0)) =
    ∑ k, Ptest.scores 0 k * Ptest.loadings 0 k :=
  ((zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.1 0 0).1

theorem logMean_test : log (Ptest.mean 0 0 : ℝ) =
    log (Ptest.offset 0 : ℝ) + Ptest.logRate 0 0 :=
  ((zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.1 0 0).2.1

theorem logOdds_test :
    log ((Ptest.zeroProb 0 0 : ℝ) / (1 - (Ptest.zeroProb 0 0 : ℝ))) =
      -(Ptest.shape * Ptest.logRate 0 0) :=
  ((zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.1 0 0).2.2.1

theorem mixture_test : (Ptest.cellLaw 0 0).map (Nat.cast : ℕ → ℝ) =
    ENNReal.ofReal (Ptest.zeroProb 0 0 : ℝ) •
      MeasureTheory.Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 - (Ptest.zeroProb 0 0 : ℝ)) •
      (MathlibExt.Probability.PoissonWeakConvergence.poissonProbMeasure
        (Ptest.mean 0 0) : MeasureTheory.Measure ℝ) :=
  ((zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.1 0 0).2.2.2.2.1

theorem anti_instance : (1 : ℝ) / (1 + exp 1 ^ Ptest.shape) <
    1 / (1 + exp 0 ^ Ptest.shape) :=
  (zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.2.1 zero_lt_one

theorem product_law_test : Ptest.countLaw =
    MeasureTheory.Measure.pi (fun c : Fin 2 × Fin 2 => Ptest.cellLaw c.1 c.2) :=
  (zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.2.2.1

theorem count_mass_test : Ptest.countLaw.real {Atest} = ∏ c : Fin 2 × Fin 2,
    ((if Atest c = 0 then (Ptest.zeroProb c.1 c.2 : ℝ) else 0) +
      (1 - (Ptest.zeroProb c.1 c.2 : ℝ)) *
        ((Ptest.mean c.1 c.2 : ℝ) ^ Atest c * exp (-(Ptest.mean c.1 c.2 : ℝ)) /
          (Atest c).factorial)) :=
  (zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.2.2.2.1

theorem masked_eq_test :
    maskedLikelihood Atest Finset.univ Ptest = Ptest.countLaw.real {Atest} :=
  (zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset).2.2.2.2.2.2.2.2.1

theorem pos_cell_mass : (Ptest.cellLaw 1 1).real {Atest (1, 1)} =
    (1 - (Ptest.zeroProb 1 1 : ℝ)) * poissonLik (Ptest.mean 1 1) (Atest (1, 1)) := by
  have hEq : ∏ c ∈ Finset.univ, (Ptest.cellLaw c.1 c.2).real {Atest c} =
      ∏ c : Fin 2 × Fin 2,
        ((if Atest c = 0 then (Ptest.zeroProb c.1 c.2 : ℝ) else 0) +
          (1 - (Ptest.zeroProb c.1 c.2 : ℝ)) *
            ((Ptest.mean c.1 c.2 : ℝ) ^ Atest c * exp (-(Ptest.mean c.1 c.2 : ℝ)) /
              (Atest c).factorial)) := by
    have h := masked_eq_test.trans count_mass_test
    simpa only [maskedLikelihood] using h
  have hplik : ∀ c : Fin 2 × Fin 2, poissonLik (Ptest.mean c.1 c.2) (Atest c) =
      (Ptest.mean c.1 c.2 : ℝ) ^ Atest c * exp (-(Ptest.mean c.1 c.2 : ℝ)) /
        (Atest c).factorial := by
    intro c
    simp only [poissonLik]
    ring
  have hcell : ∀ c : Fin 2 × Fin 2, c ≠ (1, 1) →
      (Ptest.cellLaw c.1 c.2).real {Atest c} =
        ((if Atest c = 0 then (Ptest.zeroProb c.1 c.2 : ℝ) else 0) +
          (1 - (Ptest.zeroProb c.1 c.2 : ℝ)) *
            ((Ptest.mean c.1 c.2 : ℝ) ^ Atest c * exp (-(Ptest.mean c.1 c.2 : ℝ)) /
              (Atest c).factorial)) := by
    intro c _
    have h :=
      zipMeasure_real_singleton (Ptest.zeroProb c.1 c.2) (Ptest.mean c.1 c.2) (Atest c)
    have hcell0 : Ptest.cellLaw c.1 c.2 =
        ProbabilityTheory.zipMeasure (Ptest.zeroProb c.1 c.2) (Ptest.mean c.1 c.2) := rfl
    rw [hcell0, h, hplik c]
  have hFpos : ∀ c : Fin 2 × Fin 2, 0 <
      ((if Atest c = 0 then (Ptest.zeroProb c.1 c.2 : ℝ) else 0) +
        (1 - (Ptest.zeroProb c.1 c.2 : ℝ)) *
          ((Ptest.mean c.1 c.2 : ℝ) ^ Atest c * exp (-(Ptest.mean c.1 c.2 : ℝ)) /
            (Atest c).factorial)) := by
    intro c
    have hp : 0 < (Ptest.zeroProb c.1 c.2 : ℝ) := Real.sigmoid_pos _
    have h1p : 0 < 1 - (Ptest.zeroProb c.1 c.2 : ℝ) := sub_pos.mpr (Real.sigmoid_lt_one _)
    have ho : 0 < (Ptest.offset c.1 : ℝ) := by
      rw [Ptest_offset]
      exact div_pos (Nat.cast_pos.mpr (Atest_pos _)) Atest_median_pos
    have hμ : 0 < (Ptest.mean c.1 c.2 : ℝ) := by
      change 0 < (Ptest.offset c.1 : ℝ) * exp (Ptest.logRate c.1 c.2)
      exact mul_pos ho (exp_pos _)
    have hpow : 0 < (Ptest.mean c.1 c.2 : ℝ) ^ Atest c := pow_pos hμ _
    have hexp : 0 < exp (-(Ptest.mean c.1 c.2 : ℝ)) := exp_pos _
    have hfact : 0 < ((Atest c).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfrac : 0 < (Ptest.mean c.1 c.2 : ℝ) ^ Atest c * exp (-(Ptest.mean c.1 c.2 : ℝ)) /
        (Atest c).factorial :=
      div_pos (mul_pos hpow hexp) hfact
    have h2 : 0 < (1 - (Ptest.zeroProb c.1 c.2 : ℝ)) *
        ((Ptest.mean c.1 c.2 : ℝ) ^ Atest c * exp (-(Ptest.mean c.1 c.2 : ℝ)) /
          (Atest c).factorial) :=
      mul_pos h1p hfrac
    split_ifs with hc0
    · linarith
    · linarith
  have hmem : (1, 1) ∈ (Finset.univ : Finset (Fin 2 × Fin 2)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem] at hEq
  have hrest : ∏ c ∈ Finset.univ.erase (1, 1), (Ptest.cellLaw c.1 c.2).real {Atest c} =
      ∏ c ∈ Finset.univ.erase (1, 1),
        ((if Atest c = 0 then (Ptest.zeroProb c.1 c.2 : ℝ) else 0) +
          (1 - (Ptest.zeroProb c.1 c.2 : ℝ)) *
            ((Ptest.mean c.1 c.2 : ℝ) ^ Atest c * exp (-(Ptest.mean c.1 c.2 : ℝ)) /
              (Atest c).factorial)) :=
    Finset.prod_congr rfl fun c hc => hcell c (Finset.ne_of_mem_erase hc)
  rw [hrest] at hEq
  have hRne : ∏ c ∈ Finset.univ.erase (1, 1),
      ((if Atest c = 0 then (Ptest.zeroProb c.1 c.2 : ℝ) else 0) +
        (1 - (Ptest.zeroProb c.1 c.2 : ℝ)) *
          ((Ptest.mean c.1 c.2 : ℝ) ^ Atest c * exp (-(Ptest.mean c.1 c.2 : ℝ)) /
            (Atest c).factorial)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun c _ => hFpos c)
  have hcancel : (Ptest.cellLaw 1 1).real {Atest (1, 1)} =
      ((if Atest (1, 1) = 0 then (Ptest.zeroProb 1 1 : ℝ) else 0) +
        (1 - (Ptest.zeroProb 1 1 : ℝ)) *
          ((Ptest.mean 1 1 : ℝ) ^ Atest (1, 1) * exp (-(Ptest.mean 1 1 : ℝ)) /
            (Atest (1, 1)).factorial)) :=
    mul_right_cancel₀ hRne hEq
  have hne11 : Atest (1, 1) ≠ 0 := by decide
  rw [ite_eq_right hne11, zero_add] at hcancel
  have hplik11 : poissonLik (Ptest.mean 1 1) (Atest (1, 1)) =
      (Ptest.mean 1 1 : ℝ) ^ Atest (1, 1) * exp (-(Ptest.mean 1 1 : ℝ)) /
        (Atest (1, 1)).factorial := by
    simp only [poissonLik]
    ring
  rw [hcancel, hplik11]

theorem const_path : alternatingEM Atest Finset.univ (fun _ => Ptest) := by
  intro t
  refine ⟨1, fun _ => Ptest, one_pos, rfl, rfl, fun t' _ => ⟨rfl, ?_, le_rfl⟩⟩
  by_cases h : t % 2 = 0 <;> simp [h]

theorem masked_bounds_test (t : ℕ) : 0 < maskedLikelihood Atest Finset.univ Ptest ∧
    maskedLikelihood Atest Finset.univ Ptest ≤ 1 := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 Finset.univ (fun _ => Ptest) rfl const_path
  exact h.2.2.1 t

theorem masked_converges_test : ∃ L ∈ Set.Icc (0 : ℝ) 1,
    Tendsto (fun (_ : ℕ) => maskedLikelihood Atest Finset.univ Ptest) atTop (𝓝 L) := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 Finset.univ (fun _ => Ptest) rfl const_path
  exact h.2.2.2

/-- Parameters agreeing with `Ptest` except for taxon 1's loading. -/
noncomputable def Qtest : Parameters 2 2 1 :=
  { Ptest with loadings := fun j k =>
      if j = 1 then Ptest.loadings j k + 1 else Ptest.loadings j k }

theorem Qtest_offset : Qtest.offset = Ptest.offset := by
  simp only [Qtest, Ptest]
  rfl

theorem Qtest_scores : Qtest.scores = Ptest.scores := by simp only [Qtest, Ptest]

theorem Qtest_loading_one_changes : Ptest.loadings 1 0 < Qtest.loadings 1 0 := by
  norm_num [Qtest, Ptest]

theorem Qtest_loadings_ne : Qtest.loadings ≠ Ptest.loadings := by
  intro h
  have h0 := congrFun (congrFun h 1) 0
  norm_num [Qtest, Ptest] at h0

theorem maximizer_gives_emStep_test : emStep Atest ∅ true Ptest Qtest := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have hmax := h0.2.2.2.2.2.2.2.2.2.1 ∅ true Qtest rfl rfl (by
    intro R _ _
    simp [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ])
  exact hmax

/-- The column-zero cells, with zero and positive observed counts. -/
def selectedCells : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}

theorem selectedCells_observations : selectedCells.Nonempty ∧
    (0, 0) ∈ selectedCells ∧ Atest (0, 0) = 0 ∧
    (1, 0) ∈ selectedCells ∧ 0 < Atest (1, 0) := by
  decide

private theorem Qtest_latentMass (c : Fin 2 × Fin 2) (hc : c ∈ selectedCells)
    (k : ℕ) (z : Bool) : latentMass Qtest (c, k) z = latentMass Ptest (c, k) z := by
  have hj : c.2 = 0 := by
    simp only [selectedCells, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> rfl
  simp [latentMass, Parameters.zeroProb, Parameters.mean, Parameters.logRate, Qtest, hj]

private theorem Qtest_emQ :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
      latentMass (emData Atest selectedCells) Qtest Ptest =
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
      latentMass (emData Atest selectedCells) Ptest Ptest := by
  have hmass : ∀ (t : Fin (Fintype.card selectedCells)) (z : Bool),
      latentMass Qtest (emData Atest selectedCells t) z =
        latentMass Ptest (emData Atest selectedCells t) z := by
    intro t z
    exact Qtest_latentMass _ ((Fintype.equivFin selectedCells).symm t).property _ z
  simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ, hmass]

theorem selectedCells_emStep : emStep Atest selectedCells true Ptest Qtest :=
  ⟨Qtest_offset, Qtest_scores, Qtest_emQ.ge⟩

/-- Block maximizers on the nonempty cell set give a generalized EM step. -/
theorem maximizer_gives_emStep_selectedCells_test (Q : Parameters 2 2 1)
    (hQoff : Q.offset = Ptest.offset)
    (hQfix : (if true then Q.scores = Ptest.scores
      else Q.loadings = Ptest.loadings))
    (hmax : ∀ R : Parameters 2 2 1, R.offset = Ptest.offset →
      (if true then R.scores = Ptest.scores else R.loadings = Ptest.loadings) →
      Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
        latentMass (emData Atest selectedCells) R Ptest ≤
      Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
        latentMass (emData Atest selectedCells) Q Ptest) :
    emStep Atest selectedCells true Ptest Q := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  exact h0.2.2.2.2.2.2.2.2.2.1 selectedCells true Q hQoff hQfix hmax

/-- A non-constant alternating EM path: one loading-changing block, then constant. -/
noncomputable def pathTest : ℕ → Parameters 2 2 1 :=
  fun t => if t = 0 then Ptest else Qtest

theorem pathTest_alternating : alternatingEM Atest selectedCells pathTest := by
  intro t
  by_cases ht : t = 0
  · subst ht
    refine ⟨1, pathTest, one_pos, rfl, rfl, fun t' ht' => ?_⟩
    have ht0 : t' = 0 := by omega
    subst ht0
    have htrue : decide (0 % 2 = 0) = true := by decide
    have e0 : pathTest 0 = Ptest := by simp [pathTest]
    have h01 : (0 : ℕ) + 1 = 1 := rfl
    rw [h01]
    have e1 : pathTest 1 = Qtest := by simp [pathTest]
    rw [htrue, e0, e1]
    exact selectedCells_emStep
  · have e : pathTest t = Qtest := by simp [pathTest, ht]
    have e1 : pathTest (t + 1) = Qtest := by simp [pathTest]
    rw [e, e1]
    refine ⟨1, fun _ => Qtest, one_pos, rfl, rfl, fun t' _ => ⟨rfl, ?_, le_rfl⟩⟩
    by_cases h : t % 2 = 0 <;> simp [h]

theorem pathTest_changes : (pathTest 0).loadings ≠ (pathTest 1).loadings := by
  have e0 : pathTest 0 = Ptest := by simp [pathTest]
  have e1 : pathTest 1 = Qtest := by simp [pathTest]
  rw [e0, e1]
  exact Ne.symm Qtest_loadings_ne

theorem pathTest_offset (t : ℕ) : (pathTest t).offset = Ptest.offset := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 selectedCells pathTest
    (by simp [pathTest]) pathTest_alternating
  exact h.1 t

theorem pathTest_monotone :
    Monotone (fun t => maskedLikelihood Atest selectedCells (pathTest t)) := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 selectedCells pathTest
    (by simp [pathTest]) pathTest_alternating
  exact h.2.1

theorem pathTest_bounds (t : ℕ) : 0 < maskedLikelihood Atest selectedCells (pathTest t) ∧
    maskedLikelihood Atest selectedCells (pathTest t) ≤ 1 := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 selectedCells pathTest
    (by simp [pathTest]) pathTest_alternating
  exact h.2.2.1 t

theorem pathTest_converges : ∃ L ∈ Set.Icc (0 : ℝ) 1,
    Tendsto (fun t => maskedLikelihood Atest selectedCells (pathTest t)) atTop (𝓝 L) := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 selectedCells pathTest
    (by simp [pathTest]) pathTest_alternating
  exact h.2.2.2

/-- The positive-count cell alone, for a shape-changing EM step. -/
def S1 : Finset (Fin 2 × Fin 2) := {(1, 0)}

theorem S1_count : Atest (1, 0) = 1 := by decide

/-- Parameters agreeing with `Ptest` except for a larger shape. -/
noncomputable def Qshape : Parameters 2 2 1 where
  scores := Ptest.scores
  loadings := Ptest.loadings
  offset := Ptest.offset
  offset_pos := Ptest.offset_pos
  shape := 2
  shape_pos := by norm_num
  dimension_lt := Ptest.dimension_lt

theorem Qshape_offset : Qshape.offset = Ptest.offset := by simp only [Qshape]

theorem Qshape_scores : Qshape.scores = Ptest.scores := by simp only [Qshape]

theorem Qshape_loadings : Qshape.loadings = Ptest.loadings := by simp only [Qshape]

theorem Qshape_shape : Qshape.shape = 2 := by simp only [Qshape]

theorem Ptest_shape : Ptest.shape = 1 := by simp only [Ptest]

theorem Ptest_logRate_one_zero : Ptest.logRate 1 0 = 2 := by
  simp only [Parameters.logRate, Fin.sum_univ_one]
  norm_num [Ptest]

theorem Qshape_logRate (i : Fin 2) (j : Fin 2) :
    Qshape.logRate i j = Ptest.logRate i j := by
  simp only [Parameters.logRate, Qshape_scores, Qshape_loadings]

theorem Qshape_mean_nn (i : Fin 2) (j : Fin 2) :
    Qshape.mean i j = Ptest.mean i j := by
  simp only [Parameters.mean, Qshape_offset, Qshape_logRate]

theorem Qshape_zeroProb_lt :
    (Qshape.zeroProb 1 0 : ℝ) < (Ptest.zeroProb 1 0 : ℝ) := by
  have hQ : (Qshape.zeroProb 1 0 : ℝ) =
      Real.sigmoid (-(Qshape.shape * Qshape.logRate 1 0)) := rfl
  have hP : (Ptest.zeroProb 1 0 : ℝ) =
      Real.sigmoid (-(Ptest.shape * Ptest.logRate 1 0)) := rfl
  rw [hQ, hP, Qshape_shape, Ptest_shape, Qshape_logRate 1 0, Ptest_logRate_one_zero]
  exact Real.sigmoid_strictMono (by norm_num)

private theorem Ptest_mean_pos (i : Fin 2) (j : Fin 2) :
    0 < (Ptest.mean i j : ℝ) := by
  have ho : 0 < (Ptest.offset i : ℝ) := by
    rw [Ptest_offset]
    exact div_pos (Nat.cast_pos.mpr (Atest_pos _)) Atest_median_pos
  change 0 < (Ptest.offset i : ℝ) * exp (Ptest.logRate i j)
  exact mul_pos ho (exp_pos _)

private theorem emData_S1 (t : Fin (Fintype.card S1)) :
    emData Atest S1 t = ((1, 0), 1) := by
  have hmem : ((Fintype.equivFin S1).symm t).val = (1, 0) := by
    have h := ((Fintype.equivFin S1).symm t).property
    simp only [S1, Finset.mem_singleton] at h
    exact h
  simp [emData, hmem, S1_count]

private theorem latentMass_true_S1 :
    latentMass Ptest ((1, 0), 1) true = 0 := by
  have h1 : (1 : ℕ) ≠ 0 := by decide
  simp [latentMass, h1]

private theorem latentMass_false_S1 (P : Parameters 2 2 1) :
    latentMass P ((1, 0), 1) false =
      (1 - (P.zeroProb 1 0 : ℝ)) * poissonLik (P.mean 1 0) 1 := by
  simp [latentMass]

private theorem latentMass_false_pos_S1 :
    0 < latentMass Ptest ((1, 0), 1) false := by
  have h1p : 0 < 1 - (Ptest.zeroProb 1 0 : ℝ) :=
    sub_pos.mpr (Real.sigmoid_lt_one _)
  have hlik := MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik_pos
    (Ptest_mean_pos 1 0) 1
  rw [latentMass_false_S1]
  exact mul_pos h1p hlik

private theorem marginal_S1 :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass Ptest
        ((1, 0), 1) =
      latentMass Ptest ((1, 0), 1) false := by
  simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal,
    Fintype.sum_bool, latentMass_true_S1, zero_add]

private theorem post_true_S1 :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior latentMass Ptest
        ((1, 0), 1) true = 0 := by
  simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior,
    latentMass_true_S1, zero_div]

private theorem post_false_S1 :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior latentMass Ptest
        ((1, 0), 1) false = 1 := by
  have hF := latentMass_false_pos_S1
  simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior,
    marginal_S1]
  exact div_self (ne_of_gt hF)

private theorem falseBranch_le_S1 :
    latentMass Ptest ((1, 0), 1) false ≤ latentMass Qshape ((1, 0), 1) false := by
  have hzlt := Qshape_zeroProb_lt
  have hlik := MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik_pos
    (Ptest_mean_pos 1 0) 1
  rw [latentMass_false_S1, latentMass_false_S1, Qshape_mean_nn]
  exact mul_le_mul_of_nonneg_right (by linarith) hlik.le

private theorem Qshape_emQ_S1 :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
      latentMass (emData Atest S1) Ptest Ptest ≤
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
      latentMass (emData Atest S1) Qshape Ptest := by
  simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ]
  apply Finset.sum_le_sum
  intro t _
  rw [emData_S1 t]
  simp only [Fintype.sum_bool, post_true_S1, post_false_S1, zero_mul, one_mul, zero_add]
  exact Real.log_le_log latentMass_false_pos_S1 falseBranch_le_S1

theorem S1_shape_emStep : emStep Atest S1 true Ptest Qshape :=
  ⟨Qshape_offset, Qshape_scores, Qshape_emQ_S1⟩

/-- An alternating EM path with a mass-changing shape step, then constant. -/
noncomputable def pathShape : ℕ → Parameters 2 2 1 :=
  fun t => if t = 0 then Ptest else Qshape

theorem pathShape_alternating : alternatingEM Atest S1 pathShape := by
  intro t
  by_cases ht : t = 0
  · subst ht
    refine ⟨1, pathShape, one_pos, rfl, rfl, fun t' ht' => ?_⟩
    have ht0 : t' = 0 := by omega
    subst ht0
    have htrue : decide (0 % 2 = 0) = true := by decide
    have e0 : pathShape 0 = Ptest := by simp [pathShape]
    have h01 : (0 : ℕ) + 1 = 1 := rfl
    rw [h01]
    have e1 : pathShape 1 = Qshape := by simp [pathShape]
    rw [htrue, e0, e1]
    exact S1_shape_emStep
  · have e : pathShape t = Qshape := by simp [pathShape, ht]
    have e1 : pathShape (t + 1) = Qshape := by simp [pathShape]
    rw [e, e1]
    refine ⟨1, fun _ => Qshape, one_pos, rfl, rfl, fun t' _ => ⟨rfl, ?_, le_rfl⟩⟩
    by_cases h : t % 2 = 0 <;> simp [h]

theorem pathShape_changes : (pathShape 0).shape ≠ (pathShape 1).shape := by
  have e0 : pathShape 0 = Ptest := by simp [pathShape]
  have e1 : pathShape 1 = Qshape := by simp [pathShape]
  rw [e0, e1, Qshape_shape, Ptest_shape]
  norm_num

theorem masked_S1_eq_falseBranch (P : Parameters 2 2 1) :
    maskedLikelihood Atest S1 P =
      (1 - (P.zeroProb 1 0 : ℝ)) * poissonLik (P.mean 1 0) 1 := by
  have hcell := zipMeasure_real_singleton (P.zeroProb 1 0) (P.mean 1 0) 1
  have hcell0 : P.cellLaw 1 0 =
      ProbabilityTheory.zipMeasure (P.zeroProb 1 0) (P.mean 1 0) := rfl
  have h1 : (1 : ℕ) ≠ 0 := by decide
  simp only [maskedLikelihood, S1, Finset.prod_singleton]
  change (P.cellLaw 1 0).real {Atest (1, 0)} = _
  rw [S1_count, hcell0, hcell, ite_eq_right h1, zero_add]

theorem masked_S1_strict :
    maskedLikelihood Atest S1 Ptest < maskedLikelihood Atest S1 Qshape := by
  have hzlt := Qshape_zeroProb_lt
  have hlik := MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik_pos
    (Ptest_mean_pos 1 0) 1
  rw [masked_S1_eq_falseBranch, masked_S1_eq_falseBranch, Qshape_mean_nn]
  exact mul_lt_mul_of_pos_right (by linarith) hlik

theorem pathShape_changes_mass :
    maskedLikelihood Atest S1 (pathShape 0) <
      maskedLikelihood Atest S1 (pathShape 1) := by
  have e0 : pathShape 0 = Ptest := by simp [pathShape]
  have e1 : pathShape 1 = Qshape := by simp [pathShape]
  rw [e0, e1]
  exact masked_S1_strict

theorem pathShape_offset (t : ℕ) : (pathShape t).offset = Ptest.offset := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 S1 pathShape
    (by simp [pathShape]) pathShape_alternating
  exact h.1 t

theorem pathShape_monotone :
    Monotone (fun t => maskedLikelihood Atest S1 (pathShape t)) := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 S1 pathShape
    (by simp [pathShape]) pathShape_alternating
  exact h.2.1

theorem pathShape_bounds (t : ℕ) : 0 < maskedLikelihood Atest S1 (pathShape t) ∧
    maskedLikelihood Atest S1 (pathShape t) ≤ 1 := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 S1 pathShape
    (by simp [pathShape]) pathShape_alternating
  exact h.2.2.1 t

theorem pathShape_converges : ∃ L ∈ Set.Icc (0 : ℝ) 1,
    Tendsto (fun t => maskedLikelihood Atest S1 (pathShape t)) atTop (𝓝 L) := by
  have h0 := zipfa_model_and_fitting Atest Atest_pos Ptest Ptest_offset
  have h := h0.2.2.2.2.2.2.2.2.2.2 S1 pathShape
    (by simp [pathShape]) pathShape_alternating
  exact h.2.2.2

end DomainsTest.Biology.ZIPFA
