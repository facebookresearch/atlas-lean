/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.InfinitelyManySitesHistory
import Domains.Biology.PopulationGenetics.Coalescent.BlockCounting
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for ordered genetree histories in the infinitely-many-sites model

Check label renaming, both kinds of mutation, duplicate insertion destinations, mergers of
multiple lineages, and the sampling conventions at the root.
-/

@[expose] public section

open MeasureTheory unitInterval
open scoped ENNReal NNReal

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.InfinitelyManySites

open LambdaCoalescent

-- Mutation labels do not affect the canonical genetree; type order does.
example : canonicalize [([42, 7], 1), ([88, 7], 2), ([], 3)] =
    canonicalize [([8, 9], 1), ([5, 9], 2), ([], 3)] := by decide

example : canonicalize [([42, 7], 1), ([88, 7], 2), ([], 3)] ≠
    canonicalize [([88, 7], 2), ([42, 7], 1), ([], 3)] := by decide

-- A mutation of a singleton replaces the type in place, regardless of the gap.
example : mutateType [([0], 1), ([], 3)] 0 2 = [([0, 1], 1), ([], 3)] := by decide

-- Mutation from a repeated type splits off one new lineage; the old type stays present.
example : mutateType [([], 3)] 0 1 = [([], 2), ([0], 1)] := by decide

example : mutateType [([], 3)] 0 2 = [([], 3)] := by decide

-- Two gaps around an immediately descended singleton give the same canonical state.
example : mutateType [([], 2), ([0], 1)] 0 1 = mutateType [([], 2), ([0], 1)] 0 2 := by
  decide

example : sampleSize (expandType [([0], 2), ([], 1)] 0 2) = 5 := by decide

-- Kingman's block count cannot jump from three straight to one.
example : blockJumpRate (Measure.dirac (0 : I)) 3 1 = 0 := by
  simp [blockJumpRate, mergerRate_dirac_zero]

-- The star coalescent can jump directly from three lineages to one.
example : blockJumpRate (Measure.dirac (1 : I)) 3 1 = 1 := by
  norm_num [blockJumpRate, mergerRate_of_le _ (by decide : 2 ≤ 3) (le_refl 3), integral_dirac]

-- Write the occupation integral as the time integral of the point probabilities (Tonelli).
private theorem kingman_green_integral (m : ℕ) (hm : 2 ≤ m) (hm4 : m ≤ 4) :
    blockGreen (Measure.dirac (0 : I)) 4 m =
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (KingmanBlockCounting.tavareProb 4 m t) := by
  classical
  let Q := LambdaCoalescent.blockCountingGenerator (Measure.dirac (0 : I)) 4
  let i : Fin 5 := ⟨4, by decide⟩
  let j : Fin 5 := ⟨m, by omega⟩
  let hQ : ProbabilityTheory.IsRateMatrix Q := isRateMatrix_blockCountingGenerator _ _
  let μ := ProbabilityTheory.ctmcInputMeasure hQ
  have hmat : Q = KingmanBlockCounting.blockCountingGenerator 4 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [Q, LambdaCoalescent.blockCountingGenerator,
      KingmanBlockCounting.blockCountingGenerator, Matrix.of_apply, totalMergerRate_dirac_zero,
      mergerRate_dirac_zero, Fin.ext_iff, Nat.choose]
  rw [blockGreen, dite_eq_left ⟨hm, hm4⟩]
  change (∫⁻ w, (∫⁻ t in Set.Ici (0 : ℝ),
    if ProbabilityTheory.ctmcPath Q i w t.toNNReal = j then 1 else 0) ∂μ) = _
  have htime : Measurable (fun t : ℝ => t.toNNReal) := by fun_prop
  have hpath : Measurable (fun p : (ℕ → (Fin 5 → Fin 5) × ℝ) × ℝ =>
      ProbabilityTheory.ctmcPath Q i p.1 p.2.toNNReal) :=
    (ProbabilityTheory.measurable_ctmcPath_uncurry (Q := Q) i).comp
      ((htime.comp measurable_snd).prodMk measurable_fst)
  have hind : Measurable (fun p : (ℕ → (Fin 5 → Fin 5) × ℝ) × ℝ =>
      if ProbabilityTheory.ctmcPath Q i p.1 p.2.toNNReal = j then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (hpath (measurableSet_singleton j)) measurable_const measurable_const
  rw [lintegral_lintegral_swap hind.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
  let A := {w | ProbabilityTheory.ctmcPath Q i w t.toNNReal = j}
  have hA : MeasurableSet A :=
    (ProbabilityTheory.measurable_ctmcPath (Q := Q) i t.toNNReal) (measurableSet_singleton j)
  rw [show (fun w => if ProbabilityTheory.ctmcPath Q i w t.toNNReal = j then
      (1 : ℝ≥0∞) else 0) = A.indicator 1 by ext w; simp [A, Set.indicator],
    lintegral_indicator_one hA]
  have hprob := hQ.ctmcInputMeasure_real_ctmcPath_eq i j t.toNNReal
  change μ.real A = _ at hprob
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  change ENNReal.ofReal (μ.real A) = _
  rw [hprob, Real.coe_toNNReal _ ht, ProbabilityTheory.ctmcTransition, hmat,
    KingmanBlockCounting.exp_blockCountingGenerator_apply _ _ _ _ (by change 1 ≤ m; omega)
      (by change m ≤ 4; exact hm4)]

private theorem kingman_green_four : blockGreen (Measure.dirac (0 : I)) 4 4 = 1 / 6 := by
  rw [kingman_green_integral 4 (by decide) (by decide)]
  have he (t : ℝ) : KingmanBlockCounting.tavareProb 4 4 t = Real.exp ((-6 : ℝ) * t) := by
    norm_num [KingmanBlockCounting.tavareProb, Nat.ascFactorial, Nat.descFactorial, Nat.factorial]
    rw [show -((12 : ℝ) * t / 2) = -(6 * t) by ring]
    ring
  simp_rw [he]
  have hi := integrableOn_exp_mul_Ioi (a := -6) (by norm_num) 0
  have hi' : IntegrableOn (fun t : ℝ => Real.exp ((-6 : ℝ) * t)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le), integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]

private theorem kingman_green_three : blockGreen (Measure.dirac (0 : I)) 4 3 = 1 / 3 := by
  rw [kingman_green_integral 3 (by decide) (by decide)]
  have he (t : ℝ) : KingmanBlockCounting.tavareProb 4 3 t =
      2 * (Real.exp ((-3 : ℝ) * t) - Real.exp ((-6 : ℝ) * t)) := by
    have hset : Finset.Icc 3 4 = ({3, 4} : Finset ℕ) := by decide
    unfold KingmanBlockCounting.tavareProb
    rw [hset, Finset.sum_pair (by decide)]
    norm_num [Nat.ascFactorial, Nat.descFactorial, Nat.factorial]
    rw [show -((6 : ℝ) * t / 2) = -(3 * t) by ring,
      show -((12 : ℝ) * t / 2) = -(6 * t) by ring]
    ring
  simp_rw [he]
  have hi₃ := integrableOn_exp_mul_Ioi (a := -3) (by norm_num) 0
  have hi₆ := integrableOn_exp_mul_Ioi (a := -6) (by norm_num) 0
  have hi : IntegrableOn (fun t : ℝ => 2 * (Real.exp ((-3 : ℝ) * t) -
      Real.exp ((-6 : ℝ) * t))) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr ((hi₃.sub hi₆).const_mul 2)
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ici (0 : ℝ))] (fun t : ℝ =>
      2 * (Real.exp ((-3 : ℝ) * t) - Real.exp ((-6 : ℝ) * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht' : 0 ≤ t := ht
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_sub hi₃ hi₆, integral_exp_mul_Ioi (by norm_num),
    integral_exp_mul_Ioi (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]

-- Kingman: the Green ratio is (1/6)/(1/3), the jump rate is 6, the event rate is 6,
-- and the expanded ancestral type has frequency 2/3.
example : forwardStep (Measure.dirac (0 : I)) 1 4 [([], 2), ([0], 1)] [([], 3), ([0], 1)] =
    1 / 3 := by
  norm_num [forwardStep, sampleSize, root, kingman_green_three, kingman_green_four, eventRate,
    blockJumpRate, totalMergerRate_dirac_zero, mergerRate_dirac_zero, Finset.sum_range_succ,
    Nat.choose,
    show expandType [([], 2), ([0], 1)] 0 1 = [([], 3), ([0], 1)] by decide,
    show expandType [([], 2), ([0], 1)] 1 1 = [([], 2), ([0], 2)] by decide]
  have f₁ : (6 : ℝ≥0∞) ≠ 0 := by norm_num
  have f₂ : (6 : ℝ≥0∞) ≠ ⊤ := by simp
  have h : (6 : ℝ≥0∞)⁻¹ / (3 : ℝ≥0∞)⁻¹ * 6 / 6 = 2⁻¹ := by
    rw [ENNReal.mul_div_cancel_right f₁ f₂, div_eq_mul_inv, inv_inv]
    have h6 : (6 : ℝ≥0∞) = 2 * 3 := by norm_num
    rw [mul_comm, ← div_eq_mul_inv, h6]
    calc (3 : ℝ≥0∞) / (2 * 3) = (1 * 3) / (2 * 3) := by simp
      _ = 2⁻¹ := by
        rw [ENNReal.mul_div_mul_right 1 2 (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by simp)]
        simp
  rw [h, mul_comm (2 : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  simp

-- Both mutation insertion gaps contribute to the same destination; the third does not.
example (Λ : Measure I) [IsFiniteMeasure Λ] (r : ℝ≥0) (hg : blockGreen Λ 3 3 ≠ 0) :
    forwardStep Λ r 3 [([], 2), ([0], 1)] [([], 1), ([0], 1), ([1], 1)] =
      ((r : ℝ≥0∞) * 2 / 3) / eventRate Λ r 3 + ((r : ℝ≥0∞) * 2 / 3) / eventRate Λ r 3 := by
  simp [forwardStep, sampleSize, hg, Finset.sum_range_succ, show
    mutateType [([], 2), ([0], 1)] 0 0 = [([0], 1), ([], 1), ([1], 1)] by decide, show
    mutateType [([], 2), ([0], 1)] 0 1 = [([], 1), ([0], 1), ([1], 1)] by decide, show
    mutateType [([], 2), ([0], 1)] 0 2 = [([], 1), ([0], 1), ([1], 1)] by decide, show
    mutateType [([], 2), ([0], 1)] 1 0 = [([], 2), ([0, 1], 1)] by decide, root]

variable (Λ : Measure I) [IsFiniteMeasure Λ] (r : ℝ≥0)

-- The first step, including a possible multiple merger, uses the starting law in A.1.
example : forwardStep Λ r 3 root [([], 3)] = blockGreen Λ 3 3 * blockJumpRate Λ 3 1 := by
  simp [forwardStep, sampleSize]

-- After a count is skipped, no mutation or expansion is possible there.
example (hg : blockGreen Λ 3 2 = 0) : forwardStep Λ r 3 [([], 2)] [([], 3)] = 0 := by
  simp [forwardStep, sampleSize, root, hg]

-- No mutation is generated on the one-lineage root; the size-one history stops immediately.
example : forwardStep Λ r 1 root [([0], 1)] = 0 := by simp [forwardStep, sampleSize]

example : forwardHistoryMass Λ r 1 [root] = 1 := by
  simp [forwardHistoryMass, pathProduct, stopMass]

example : targetHistoryMass Λ r root [root, [([], 2)]] = 0 := by
  norm_num [targetHistoryMass, forwardHistoryMass, root]

open scoped Classical in
-- At the root the target measure is a point mass on the one-state history.
private theorem root_target (h : List Genetree) :
    targetHistoryMass Λ r root h = if h = [root] then 1 else 0 := by
  have hz (a b : Genetree) : forwardStep Λ r 1 a b = 0 := by
    have hs (s : Genetree) (P : Prop) : ¬(2 ≤ sampleSize s ∧ sampleSize s ≤ 1 ∧ P) := by
      rintro ⟨h₁, h₂, _⟩
      omega
    simp [forwardStep, hs]
  have hprod (s : List Genetree) (hs : 2 ≤ s.length) :
      pathProduct (forwardStep Λ r 1) s = 0 := by
    rcases s with _ | ⟨a, _ | ⟨b, tail⟩⟩
    · simp at hs
    · simp at hs
    · simp [pathProduct, hz]
  rcases h with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · simp [targetHistoryMass]
  · by_cases ha : a = root
    · subst a
      simp [targetHistoryMass, forwardHistoryMass, pathProduct, stopMass, sampleSize, root]
    · simp [targetHistoryMass, ha]
  · have hzero : pathProduct (forwardStep Λ r 1) (a :: b :: tail).reverse = 0 :=
      hprod _ (by simp)
    have hsize : sampleSize root = 1 := rfl
    have hne : a :: b :: tail ≠ [root] := by simp
    rw [ite_eq_right hne]
    unfold targetHistoryMass
    rw [hsize]
    by_cases ha : a = root
    · have hhead : (a :: b :: tail).head? = some root := by simp [ha]
      rw [ite_eq_left hhead]
      unfold forwardHistoryMass
      split_ifs
      · split <;> simp only [hzero, zero_mul]
      · rfl
    · simp [ha]

example : optimalHistoryMass Λ r root [root] = 1 := by
  classical
  have hp : samplingMass Λ r root = 1 := by
    simp only [samplingMass, root_target Λ r]
    rw [tsum_eq_single [root]]
    · simp
    · intro h hh
      simp [hh]
  simp [optimalHistoryMass, hp, root_target]

example : backwardStep Λ r 3 root root = 1 := by simp [backwardStep]

-- The Green function omits the absorption time at count one and larger counts than the start.
example : blockGreen Λ 3 1 = 0 := by simp [blockGreen]

example : blockGreen Λ 3 4 = 0 := by simp [blockGreen]

end MathlibExt.Biology.PopulationGenetics.Coalescent.InfinitelyManySites
