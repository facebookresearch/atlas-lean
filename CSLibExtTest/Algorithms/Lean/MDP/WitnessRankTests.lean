/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.WitnessRank
import Mathlib.Tactic.FinCases

/-!
# Tests for the witness rank of a class of models of a contextual decision process

The first test process has horizon `1`, contexts `0` on the first level and `1, 2` on the second,
actions `Bool`, and the initial context `0`. Every reward law is a Dirac mass.

* The true model `M⋆` (`mTrue`) moves every context to `1` with reward `0`. The candidate `M'`
  (`mCand`) moves every context to `2`, with reward `1` for the action `true` and `0` for
  `false`; so `Q_{M'}(0, true) = 1`, `Q_{M'}(0, false) = 0`, `V_{M'}(0) = 1`, and `Q_{M'}` and
  `V_{M'}` vanish on the contexts `1, 2`, and the initial values are `v_{M'} = 1` and
  `v_{M⋆} = 0`. The policy that always plays `true` is optimal for both models.
* With actions from that policy, the average Bellman error of `M'` at step `0` is `1`
  (`Q_{M'}(0, true) - 0 - Q_{M'}(1, true)`), whatever policy chooses the contexts.
* For the class of all measurable test functions bounded by `1`, the witnessed misfit of `M'` is
  `2`: twice the distance `1` between the Dirac masses at `(1, 2)` and `(0, 1)`.
* For the class `{f, -f}` with `f(x, a, r, x') = r + V_{M'}(x')`, the witnessed misfit is `1`, the
  average Bellman error, and so is the average of the per-context suprema, as only the context `0`
  is reached.
* The class `{M⋆}` has witness rank `0` for every nonempty class of test functions, every `κ` and
  every `β ≥ 0`: the only matrix between `κ 𝓔_B = 0` and `𝒲 = 0` is `0`.
* The class `{±g_{M⋆}, ±g_{M'}}` with `g_M(x, a, r, x') = max 0 (min r 1) + V_M(x')`, bounded by
  `2`, satisfies Bellman domination for `{M⋆, M'}`, which then has witness rank `1` for
  `κ ∈ (0, 1]` and `β ≥ 1`: every matrix of `𝒩_{κ,0}` has entries at least `κ` in the column of
  `M'`, so it is not `0`, and the matrix with column `M'` equal to `1` and column `M⋆` equal to
  `0` factors as `(1, 1)ᵀ (0, 1)`, so it attains the witness rank. With horizon `1`, the witness
  rank over all steps is the same `1`.

A second process has horizon `2`, contexts `0` on the first level, `1, 2` on the second and `3` on
the third, actions `Bool`, the initial context `0` and Dirac reward laws, so that the context
reached at step `1` depends on the model and on the policy. The true model `dTrue` moves `0` to `1`
under `true` and to `2` under `false`, with reward `0`; the candidate `dCand` moves `0` to `2`
under `true` and to `1` under `false`, with reward `1` in the context `1` and `0` elsewhere; both
move `1` and `2` to `3`.

* With contexts from `π = true` in the true model and actions from `π' = false`, the context at
  step `1` is `1`: the witnessed misfit of `dCand` for the test functions bounded by `1` is `2`
  and its average Bellman error is `1`. With contexts from `π = false`, the context is `2` and
  both are `0`. Contexts drawn in `dCand`, or by `π'`, would reach `2` in the first case.
* The kernel of `dCand` at `(1, false)` is the Dirac mass at `(r, x') = (1, 3)`, and that of `dTrue`
  the Dirac mass at `(0, 3)`; with contexts from `π = true` in `dTrue` and actions from
  `π' = false`, the joint law of `((x_1, a_1), (r, x'))` is the Dirac mass at `((1, false), (1, 3))`
  under `dCand` and at `((1, false), (0, 3))` under `dTrue`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.WitnessRankTest

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision ContextualDecisionProcess

/-- The levels: context `0` on the first level, contexts `1` and `2` on the second. -/
def testLevel : Fin 3 → Fin (1 + 1) := fun i => if i = 0 then 0 else 1

/-- The model starting in `0`, moving every context to `next`, with reward `rew a` for the
action `a`. -/
noncomputable def testModel (next : Fin 3) (hnext : next ≠ 0) (rew : Bool → ℝ)
    (hrew : ∀ a, rew a ∈ Set.Icc (0 : ℝ) 1) :
    ContextualDecisionProcess (Fin 3) Bool testLevel where
  init := PMF.pure 0
  trans _ _ := PMF.pure next
  reward _ a := Measure.dirac (rew a)
  isProbabilityMeasure_reward _ _ := inferInstance
  ae_reward_mem_Icc _ a := (ae_dirac_iff measurableSet_Icc).mpr (hrew a)
  level_eq_zero_of_mem_support_init x hx := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    rfl
  level_eq_succ_of_mem_support_trans x a x' hx hx' := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx'
    subst hx'
    have hx0 : x = 0 := by
      by_contra h
      simp [testLevel, h] at hx
    subst hx0
    simp [testLevel, hnext]

/-- The true model: every context moves to `1`, with reward `0`. -/
noncomputable def mTrue : ContextualDecisionProcess (Fin 3) Bool testLevel :=
  testModel 1 (by decide) (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)

/-- The candidate: every context moves to `2`, with reward `1` for `true` and `0` for `false`. -/
noncomputable def mCand : ContextualDecisionProcess (Fin 3) Bool testLevel :=
  testModel 2 (by decide) (fun a => if a then 1 else 0) (fun a => by cases a <;> simp)

theorem stepLaw_testModel (next hnext rew hrew) (x : Fin 3) (a : Bool) :
    (testModel next hnext rew hrew).stepLaw x a = Measure.dirac (rew a, next) := by
  simp [stepLaw, testModel, PMF.toMeasure_pure, Measure.dirac_prod_dirac]

theorem contextLaw_testModel (next hnext rew hrew) (π : Fin 3 → Bool) :
    (testModel next hnext rew hrew).contextLaw π 0 = PMF.pure 0 := rfl

theorem optActionValue_testModel (next hnext rew hrew) (x : Fin 3) (a : Bool) :
    (testModel next hnext rew hrew).optActionValue x a = if x = 0 then rew a else 0 := by
  fin_cases x <;>
    simp [optActionValue, testLevel, actionValueToGo, valueToGo, meanReward, testModel]

theorem optValue_mTrue (x : Fin 3) : mTrue.optValue x = 0 := by
  rw [optValue_eq_iSup]
  simp [mTrue, optActionValue_testModel]

theorem optValue_mCand (x : Fin 3) : mCand.optValue x = if x = 0 then 1 else 0 := by
  rw [optValue_eq_iSup]
  simp only [mCand, optActionValue_testModel]
  split_ifs with hx
  · refine le_antisymm (ciSup_le fun a => by cases a <;> simp) ?_
    exact le_ciSup_of_le (Set.finite_range _).bddAbove true (by simp)
  · simp

-- `v_{M'} = V_{M'}(0) = 1`, the initial context being `0`; `v_{M⋆} = 0`.
theorem initialValue_mCand : mCand.initialValue = 1 := by
  change ∫ x, mCand.optValue x ∂(PMF.pure 0).toMeasure = 1
  rw [PMF.toMeasure_pure, integral_dirac, optValue_mCand]
  simp

theorem initialValue_mTrue : mTrue.initialValue = 0 := by
  change ∫ x, mTrue.optValue x ∂(PMF.pure 0).toMeasure = 0
  rw [PMF.toMeasure_pure, integral_dirac, optValue_mTrue]

theorem isOptimalPolicy_mTrue : mTrue.IsOptimalPolicy fun _ => true := fun x a => by
  simp [mTrue, optActionValue_testModel]

theorem isOptimalPolicy_mCand : mCand.IsOptimalPolicy fun _ => true := fun x a => by
  simp only [mCand, optActionValue_testModel]
  split_ifs <;> cases a <;> simp

-- `𝓔_B = Q_{M'}(0, true) - 0 - Q_{M'}(1, true) = 1`.
theorem avgBellmanError_mCand (π : Fin 3 → Bool) :
    avgBellmanError mTrue π (fun _ => true) mCand 0 = 1 := by
  simp only [avgBellmanError, mTrue, contextLaw_testModel, PMF.toMeasure_pure, stepLaw_testModel]
  rw [integral_dirac, integral_dirac]
  simp [mCand, optActionValue_testModel]

open Classical in
-- `𝒲 = 2 sup_B |δ_{(1, 2)}(B) - δ_{(0, 1)}(B)| = 2` for the test functions bounded by `1`.
theorem witnessedMisfit_bounded_mCand (π : Fin 3 → Bool) :
    witnessedMisfit mTrue π (fun _ => true) mCand 0 {f | Measurable f ∧ ∀ z, |f z| ≤ 1} =
      2 := by
  rw [(witnessedMisfit_eq_integral_totalVariationDist mTrue mCand π (fun _ => true) 0).1]
  simp only [mTrue, contextLaw_testModel, PMF.toMeasure_pure, integral_dirac, mCand,
    stepLaw_testModel, MathlibExt.Probability.TotalVariationDistance.totalVariationDist_dirac]
  norm_num
  rfl

/-- The test function `f(x, a, r, x') = r + V_{M'}(x')`. -/
noncomputable def candTest : Fin 3 × Bool × ℝ × Fin 3 → ℝ :=
  fun p => p.2.2.1 + mCand.optValue p.2.2.2

theorem integral_misfitAt_candTest (π : Fin 3 → Bool) :
    ∫ x, misfitAt mTrue mCand (fun _ => true) candTest x ∂(mTrue.contextLaw π 0).toMeasure =
      1 := by
  rw [← avgBellmanError_eq_integral_misfitAt mTrue mCand π (fun _ => true) 0
    isOptimalPolicy_mCand zero_lt_one (fun _ _ _ _ _ => rfl), avgBellmanError_mCand]

-- `𝒲 = max (1, -1) = 1` for the class `{f, -f}`, equal to `𝓔_B`.
theorem witnessedMisfit_candTest (π : Fin 3 → Bool) :
    witnessedMisfit mTrue π (fun _ => true) mCand 0 {candTest, -candTest} = 1 := by
  have h1 := integral_misfitAt_candTest π
  have h2 : ∫ x, misfitAt mTrue mCand (fun _ => true) (-candTest) x
      ∂(mTrue.contextLaw π 0).toMeasure = -1 := by
    simp only [misfitAt_neg, integral_neg, h1]
  refine le_antisymm (iSup₂_le fun f hf => ?_)
    (le_iSup₂_of_le candTest (Set.mem_insert _ _) (by rw [h1]; rfl))
  rcases hf with rfl | hf
  · rw [h1]
    rfl
  · rw [Set.mem_singleton_iff] at hf
    subst hf
    rw [h2]
    exact EReal.coe_le_coe_iff.mpr (by norm_num)

theorem contextLaw_mTrue (π : Fin 3 → Bool) : mTrue.contextLaw π 0 = PMF.pure 0 := rfl

-- The average of the per-context suprema over `{f, -f}` is also `1`: only `0` is reached.
theorem avgPerContextMisfit_candTest (π : Fin 3 → Bool) :
    avgPerContextMisfit mTrue π (fun _ => true) mCand 0 {candTest, -candTest} = 1 := by
  have h1 : misfitAt mTrue mCand (fun _ => true) candTest 0 = 1 := by
    have := integral_misfitAt_candTest π
    rwa [contextLaw_mTrue, PMF.toMeasure_pure, integral_dirac] at this
  have hneg : misfitAt mTrue mCand (fun _ => true) (-candTest) 0 = -1 := by
    rw [misfitAt_neg, h1]
  have hval : ∀ f : ({candTest, -candTest} : Set (Fin 3 × Bool × ℝ × Fin 3 → ℝ)),
      misfitAt mTrue mCand (fun _ => true) f 0 ≤ 1 := by
    rintro ⟨f, hf⟩
    rcases hf with rfl | hf
    · exact h1.le
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      rw [hneg]
      norm_num
  have : Nonempty ({candTest, -candTest} : Set (Fin 3 × Bool × ℝ × Fin 3 → ℝ)) :=
    ⟨⟨candTest, Set.mem_insert _ _⟩⟩
  rw [avgPerContextMisfit, contextLaw_mTrue, PMF.toMeasure_pure, integral_dirac]
  refine le_antisymm (ciSup_le hval) ?_
  exact le_ciSup_of_le ⟨1, by rintro _ ⟨f, rfl⟩; exact hval f⟩ ⟨candTest, Set.mem_insert _ _⟩
    h1.ge

-- The class `{M⋆}` has witness rank `0`.
theorem witnessRank_singleton {𝓕 : Set (Fin 3 × Bool × ℝ × Fin 3 → ℝ)} (hne : 𝓕.Nonempty)
    (κ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    witnessRank mTrue (fun _ _ => true) {mTrue} 𝓕 κ β 0 = 0 := by
  refine le_antisymm ?_ zero_le
  have hmem : (0 : Matrix ({mTrue} : Finset _) ({mTrue} : Finset _) ℝ) ∈
      witnessMatrices mTrue (fun _ _ => true) {mTrue} 𝓕 κ 0 := by
    rintro ⟨M, hM⟩ ⟨M', hM'⟩
    rw [Finset.mem_singleton] at hM hM'
    subst hM hM'
    refine ⟨?_, ?_⟩
    · rw [avgBellmanError_self mTrue (fun _ => true) (fun _ => true) 0 isOptimalPolicy_mTrue
        zero_lt_one]
      simp
    · rw [witnessedMisfit_self mTrue (fun _ => true) (fun _ => true) 0 hne]
      simp
  exact (witnessRank_le_of_mem hmem β).trans_eq (Matrix.boundedFactorizationRank_zero hβ)

/-- The clipped value test function `g_M(x, a, r, x') = max 0 (min r 1) + V_M(x')`. -/
noncomputable def clipTest (M : ContextualDecisionProcess (Fin 3) Bool testLevel) :
    Fin 3 × Bool × ℝ × Fin 3 → ℝ :=
  fun p => max 0 (min p.2.2.1 1) + M.optValue p.2.2.2

/-- The class `{±g_{M⋆}, ±g_{M'}}`. -/
noncomputable def clipClass : Set (Fin 3 × Bool × ℝ × Fin 3 → ℝ) :=
  {clipTest mTrue, -clipTest mTrue, clipTest mCand, -clipTest mCand}

theorem clipTest_eq (M : ContextualDecisionProcess (Fin 3) Bool testLevel) (x : Fin 3)
    (a : Bool) (r : ℝ) (x' : Fin 3) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    clipTest M (x, a, r, x') = r + M.optValue x' := by
  simp [clipTest, min_eq_left hr.2, max_eq_right hr.1]

theorem abs_clipTest_le (M : ContextualDecisionProcess (Fin 3) Bool testLevel) (z) :
    |clipTest M z| ≤ 2 := by
  have hV := M.optValue_mem_Icc z.2.2.2
  have h0 : 0 ≤ max 0 (min z.2.2.1 1) := le_max_left _ _
  have h1 : max 0 (min z.2.2.1 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  simp only [clipTest]
  rw [abs_of_nonneg (by linarith [hV.1])]
  norm_num at hV
  linarith [hV.2]

open Classical in
-- Bellman domination holds, through the clipped value test functions.
theorem isBellmanDominated_clipClass :
    IsBellmanDominated mTrue (fun _ _ => true) {mTrue, mCand} clipClass := by
  refine isBellmanDominated_of_forall_mem ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simp only [clipClass, Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl <;> simp
  · exact (((Set.finite_singleton _).insert _).insert _).insert _
  · intro f hf z
    simp only [clipClass, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simpa using abs_clipTest_le _ z
  · intro M hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl
    · exact isOptimalPolicy_mTrue
    · exact isOptimalPolicy_mCand
  · intro M hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl
    · exact ⟨clipTest mTrue, by simp [clipClass], clipTest_eq mTrue⟩
    · exact ⟨clipTest mCand, by simp [clipClass], clipTest_eq mCand⟩

theorem mTrue_ne_mCand : mTrue ≠ mCand := by
  intro h
  have := congrArg (fun M : ContextualDecisionProcess (Fin 3) Bool testLevel => M.trans 0 true 1) h
  simp [mTrue, mCand, testModel] at this

open Classical in
/-- The matrix indexed by `{M⋆, M'}` with column `M'` equal to `1` and column `M⋆` equal to `0`. -/
noncomputable def columnMatrix : Matrix ({mTrue, mCand} : Finset _) ({mTrue, mCand} : Finset _) ℝ :=
  fun _ M' => if (M' : ContextualDecisionProcess (Fin 3) Bool testLevel) = mCand then 1 else 0

theorem one_le_witnessedMisfit_mCand (π : Fin 3 → Bool) :
    ((1 : ℝ) : EReal) ≤ witnessedMisfit mTrue π (fun _ => true) mCand 0 clipClass := by
  have := avgBellmanError_le_witnessedMisfit mTrue mCand π (fun _ => true) 0
    isOptimalPolicy_mCand zero_lt_one (𝓕 := clipClass) (f := clipTest mCand)
    (by simp [clipClass]) (clipTest_eq mCand)
  rwa [avgBellmanError_mCand] at this

open Classical in
-- For `κ ≤ 1`, `columnMatrix` lies in `𝒩_{κ,0}`: `κ 𝓔_B ≤ 0 = 𝒲` in the column of `M⋆` and
-- `κ 𝓔_B = κ ≤ 1 ≤ 𝒲` in the column of `M'`.
theorem columnMatrix_mem {κ : ℝ} (hκ1 : κ ≤ 1) :
    columnMatrix ∈ witnessMatrices mTrue (fun _ _ => true) {mTrue, mCand} clipClass κ 0 := by
  have hne : clipClass.Nonempty := ⟨clipTest mTrue, by simp [clipClass]⟩
  rintro ⟨M, hM⟩ ⟨M', hM'⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM'
  rcases hM' with rfl | rfl
  · simp only [columnMatrix, mTrue_ne_mCand, ite_false]
    refine ⟨?_, ?_⟩
    · rw [avgBellmanError_self mTrue (fun _ => true) (fun _ => true) 0 isOptimalPolicy_mTrue
        zero_lt_one]
      simp
    · rw [witnessedMisfit_self mTrue (fun _ => true) (fun _ => true) 0 hne]
      simp
  · simp only [columnMatrix, ite_true]
    exact ⟨by rw [avgBellmanError_mCand]; linarith, one_le_witnessedMisfit_mCand _⟩

open Classical in
-- `columnMatrix = (1, 1)ᵀ (0, 1)` has `rank(columnMatrix, β) ≤ 1` for `β ≥ 1`.
theorem boundedFactorizationRank_columnMatrix_le {β : ℝ} (hβ : 1 ≤ β) :
    columnMatrix.boundedFactorizationRank β ≤ 1 := by
  have h := Matrix.boundedFactorizationRank_le (B := columnMatrix) (β := β) (k := 1)
    (Matrix.of fun _ _ => 1) (Matrix.of fun M' _ =>
      if (M' : ContextualDecisionProcess (Fin 3) Bool testLevel) = mCand then 1 else 0)
    (by ext M M'; simp [columnMatrix, Matrix.mul_apply]) fun M M' => by
      change ‖WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))‖ *
        ‖WithLp.toLp 2 (fun _ : Fin 1 =>
          if (M' : ContextualDecisionProcess (Fin 3) Bool testLevel) = mCand then (1 : ℝ)
          else 0)‖ ≤ β
      split_ifs <;> simp [EuclideanSpace.norm_eq] <;> linarith
  exact_mod_cast h

open Classical in
-- Every matrix of `𝒩_{κ,0}` with `κ > 0` has rank at least `1`: its entries in the column of `M'`
-- are at least `κ`, so it is not `0`.
theorem one_le_boundedFactorizationRank_of_mem {κ β : ℝ} (hκ0 : 0 < κ)
    {B : Matrix ({mTrue, mCand} : Finset _) ({mTrue, mCand} : Finset _) ℝ}
    (hB : B ∈ witnessMatrices mTrue (fun _ _ => true) {mTrue, mCand} clipClass κ 0) :
    1 ≤ B.boundedFactorizationRank β := by
  rw [Order.one_le_iff_pos, pos_iff_ne_zero]
  intro h0
  have hB0 := Matrix.eq_zero_of_boundedFactorizationRank_eq_zero h0
  have hpos := (hB ⟨mCand, by simp⟩ ⟨mCand, by simp⟩).1
  rw [hB0, avgBellmanError_mCand] at hpos
  simp at hpos
  linarith

open Classical in
-- The class `{M⋆, M'}` has witness rank `1` for `κ ∈ (0, 1]` and `β ≥ 1`.
theorem witnessRank_clipClass {κ β : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 1 ≤ β) :
    witnessRank mTrue (fun _ _ => true) {mTrue, mCand} clipClass κ β 0 = 1 :=
  le_antisymm ((witnessRank_le_of_mem (columnMatrix_mem hκ1) β).trans
      (boundedFactorizationRank_columnMatrix_le hβ))
    (le_iInf₂ fun _ hB => one_le_boundedFactorizationRank_of_mem hκ0 hB)

open Classical in
-- `columnMatrix` attains the witness rank `1`.
theorem boundedFactorizationRank_columnMatrix {κ β : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hβ : 1 ≤ β) : columnMatrix.boundedFactorizationRank β =
      witnessRank mTrue (fun _ _ => true) {mTrue, mCand} clipClass κ β 0 := by
  rw [witnessRank_clipClass hκ0 hκ1 hβ]
  exact le_antisymm (boundedFactorizationRank_columnMatrix_le hβ)
    (one_le_boundedFactorizationRank_of_mem hκ0 (columnMatrix_mem hκ1))

open Classical in
-- With horizon `1` the only step is `0`, so the witness rank over all steps is also `1`.
theorem maxWitnessRank_clipClass {κ β : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 1 ≤ β) :
    maxWitnessRank mTrue (fun _ _ => true) {mTrue, mCand} clipClass κ β = 1 := by
  rw [maxWitnessRank, iSup_unique]
  exact witnessRank_clipClass hκ0 hκ1 hβ

section StepOne

/-- The levels of a second process, of horizon `2`: context `0` on the first level, `1` and `2` on
the second, and `3` on the third. -/
def deepLevel : Fin 4 → Fin (2 + 1) := ![0, 1, 1, 2]

/-- The model of the second process starting in `0`, moving `x` to `next x a` under the action
`a`, with reward `rew x` in the context `x`. -/
noncomputable def deepModel (next : Fin 4 → Bool → Fin 4)
    (hnext : ∀ x a, (deepLevel x : ℕ) < 2 → (deepLevel (next x a) : ℕ) = deepLevel x + 1)
    (rew : Fin 4 → ℝ) (hrew : ∀ x, rew x ∈ Set.Icc (0 : ℝ) 1) :
    ContextualDecisionProcess (Fin 4) Bool deepLevel where
  init := PMF.pure 0
  trans x a := PMF.pure (next x a)
  reward x _ := Measure.dirac (rew x)
  isProbabilityMeasure_reward _ _ := inferInstance
  ae_reward_mem_Icc x _ := (ae_dirac_iff measurableSet_Icc).mpr (hrew x)
  level_eq_zero_of_mem_support_init x hx := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    rfl
  level_eq_succ_of_mem_support_trans x a x' hx hx' := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hx'
    subst hx'
    exact hnext x a hx

/-- The true model of the second process: `true` moves `0` to `1` and `false` moves it to `2`,
the other contexts move to `3`, and every reward is `0`. -/
noncomputable def dTrue : ContextualDecisionProcess (Fin 4) Bool deepLevel :=
  deepModel (fun x a => if x = 0 then (if a then 1 else 2) else 3) (by decide) (fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩)

/-- The candidate of the second process: `true` moves `0` to `2` and `false` moves it to `1`, the
other contexts move to `3`, and the reward is `1` in the context `1` and `0` elsewhere. -/
noncomputable def dCand : ContextualDecisionProcess (Fin 4) Bool deepLevel :=
  deepModel (fun x a => if x = 0 then (if a then 2 else 1) else 3) (by decide)
    (fun x => if x = 1 then 1 else 0) (fun x => by split_ifs <;> simp)

theorem stepLaw_deepModel (next hnext rew hrew) (x : Fin 4) (a : Bool) :
    (deepModel next hnext rew hrew).stepLaw x a = Measure.dirac (rew x, next x a) := by
  simp [stepLaw, deepModel, PMF.toMeasure_pure, Measure.dirac_prod_dirac]

-- The context reached at step `1` is `next 0 (π 0)`.
theorem contextLaw_deepModel_one (next hnext rew hrew) (π : Fin 4 → Bool) :
    (deepModel next hnext rew hrew).contextLaw π 1 = PMF.pure (next 0 (π 0)) := by
  change (PMF.pure 0).bind (fun x => PMF.pure (next x (π x))) = _
  rw [PMF.pure_bind]

-- `Q_{M'}(1, a) = 1`, and `Q_{M'}` vanishes on the contexts `2` and `3`.
theorem optActionValue_dCand (x : Fin 4) (a : Bool) (hx : x ≠ 0) :
    dCand.optActionValue x a = if x = 1 then 1 else 0 := by
  fin_cases x
  · exact absurd rfl hx
  all_goals
    simp [dCand, deepModel, optActionValue, deepLevel, actionValueToGo, valueToGo, meanReward]

open Classical in
-- With contexts from `π = true` in `M⋆` and actions from `π' = false`, the context at step `1` is
-- `1`, where `M'_{1, false} = δ_{(1, 3)}` and `M⋆_{1, false} = δ_{(0, 3)}`: `𝒲 = 2`. Contexts drawn
-- in `M'`, or by `π'`, would reach `2`, where the two laws agree.
theorem witnessedMisfit_bounded_step_one :
    witnessedMisfit dTrue (fun _ => true) (fun _ => false) dCand 1
      {f | Measurable f ∧ ∀ z, |f z| ≤ 1} = 2 := by
  rw [(witnessedMisfit_eq_integral_totalVariationDist dTrue dCand (fun _ => true)
    (fun _ => false) 1).1]
  simp only [dTrue, dCand, contextLaw_deepModel_one, PMF.toMeasure_pure, integral_dirac,
    stepLaw_deepModel, MathlibExt.Probability.TotalVariationDistance.totalVariationDist_dirac]
  norm_num
  rfl

open Classical in
-- With contexts from `π = false`, the context at step `1` is `2`, where the laws agree: `𝒲 = 0`.
theorem witnessedMisfit_bounded_step_one_false :
    witnessedMisfit dTrue (fun _ => false) (fun _ => false) dCand 1
      {f | Measurable f ∧ ∀ z, |f z| ≤ 1} = 0 := by
  rw [(witnessedMisfit_eq_integral_totalVariationDist dTrue dCand (fun _ => false)
    (fun _ => false) 1).1]
  simp only [dTrue, dCand, contextLaw_deepModel_one, PMF.toMeasure_pure, integral_dirac,
    stepLaw_deepModel, MathlibExt.Probability.TotalVariationDistance.totalVariationDist_dirac]
  norm_num

-- `𝓔_B = Q_{M'}(1, false) - 0 - Q_{M'}(3, false) = 1` at step `1`, with contexts from `π = true`
-- in `M⋆`; at the context `2` it would be `0`.
theorem avgBellmanError_step_one :
    avgBellmanError dTrue (fun _ => true) (fun _ => false) dCand 1 = 1 := by
  simp only [avgBellmanError, contextLaw_deepModel_one, dTrue, PMF.toMeasure_pure,
    stepLaw_deepModel]
  rw [integral_dirac, integral_dirac]
  norm_num [optActionValue_dCand]

-- With contexts from `π = false`, `𝓔_B = Q_{M'}(2, false) - 0 - Q_{M'}(3, false) = 0`.
theorem avgBellmanError_step_one_false :
    avgBellmanError dTrue (fun _ => false) (fun _ => false) dCand 1 = 0 := by
  simp only [avgBellmanError, contextLaw_deepModel_one, dTrue, PMF.toMeasure_pure,
    stepLaw_deepModel]
  rw [integral_dirac, integral_dirac]
  norm_num [optActionValue_dCand]

-- The kernel of the candidate gives `(r, x') = (1, 3)` at `(1, false)`: reward `1` in the context
-- `1`, then the context `3`; that of the true model gives `(0, 3)`.
theorem stepKernel_dCand : stepKernel dCand (1, false) = Measure.dirac ((1 : ℝ), (3 : Fin 4)) := by
  change dCand.stepLaw 1 false = _
  simp [dCand, stepLaw_deepModel]

theorem stepKernel_dTrue : stepKernel dTrue (1, false) = Measure.dirac ((0 : ℝ), (3 : Fin 4)) := by
  change dTrue.stepLaw 1 false = _
  simp [dTrue, stepLaw_deepModel]

-- Running `π = true` in the true model reaches the context `1` at step `1`.
theorem contextLaw_dTrue_one : dTrue.contextLaw (fun _ => true) 1 = PMF.pure 1 := by
  rw [dTrue, contextLaw_deepModel_one]
  simp

-- A Dirac law composed with a kernel.
private theorem dirac_compProd_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] (a : α) (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsSFiniteKernel κ] :
    (Measure.dirac a).compProd κ = (κ a).map (Prod.mk a) := by
  ext s hs
  rw [Measure.dirac_compProd_apply hs, Measure.map_apply measurable_prodMk_left hs]

-- With contexts from `π = true` in the true model and actions from `π' = false`, the joint law of
-- `((x_1, a_1), (r, x'))` under the candidate is the Dirac mass at `((1, false), (1, 3))`, and
-- under the true model the Dirac mass at `((1, false), (0, 3))`.
theorem jointLaw_dCand_step_one :
    jointLaw dTrue (fun _ => true) (fun _ => false) dCand 1 =
      Measure.dirac (((1 : Fin 4), false), ((1 : ℝ), (3 : Fin 4))) := by
  rw [jointLaw, contextLaw_dTrue_one]
  simp only [PMF.pure_map, PMF.toMeasure_pure]
  rw [dirac_compProd_eq_map, stepKernel_dCand, Measure.map_dirac' measurable_prodMk_left]

theorem jointLaw_dTrue_step_one :
    jointLaw dTrue (fun _ => true) (fun _ => false) dTrue 1 =
      Measure.dirac (((1 : Fin 4), false), ((0 : ℝ), (3 : Fin 4))) := by
  rw [jointLaw, contextLaw_dTrue_one]
  simp only [PMF.pure_map, PMF.toMeasure_pure]
  rw [dirac_compProd_eq_map, stepKernel_dTrue, Measure.map_dirac' measurable_prodMk_left]

end StepOne

end Cslib.Algorithms.Lean.MarkovDecision.WitnessRankTest
