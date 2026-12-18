/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.IdenticalUntilBadRun
public import CSLibExt.Crypto.Framework.Monadic

/-!
# Planted-query guessing

DRAFT
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Crypto.Framework

universe u v w

namespace LazySampling

variable {σ : Type*} {X : Type u} {Y : Type v}

/-- DRAFT latch. -/
noncomputable def latchTargetBad (isTarget : X → Bool) (isBad : X → σ → Bool)
    (H : σ → X → PMF (Y × σ)) (s : σ × Bool) (q : X) : PMF (Y × (σ × Bool)) :=
  (H s.1 q).map fun p => (p.1, (p.2, s.2 || (isTarget q && isBad q s.1)))

-- Forgetting the flag of a latched run gives the run of the handler itself.
theorem map_runState_latchTargetBad {α : Type*} (isTarget : X → Bool) (isBad : X → σ → Bool)
    (H : σ → X → PMF (Y × σ)) (c : OracleComp X Y α) (s : σ) (b : Bool) :
    (runState (latchTargetBad isTarget isBad H) c (s, b)).map (fun p => (p.1, p.2.1)) =
      runState H c s := by
  induction c generalizing s b with
  | pure a => rw [runState, runState, PMF.pure_map]
  | liftBind q k ih =>
    rw [runState, runState, PMF.map_bind, latchTargetBad, PMF.bind_map]
    congr 1
    funext p
    exact ih p.1 p.2 _

-- One step of a latched run from a lowered flag.
theorem runState_latchTargetBad_liftBind {α : Type*} (isTarget : X → Bool)
    (isBad : X → σ → Bool) (H : σ → X → PMF (Y × σ)) (q : X) (k : Y → OracleComp X Y α)
    (s : σ) :
    runState (latchTargetBad isTarget isBad H) (.liftBind q k) (s, false) =
      (H s q).bind fun p =>
        runState (latchTargetBad isTarget isBad H) (k p.1) (p.2, isTarget q && isBad q s) := by
  rw [runState, latchTargetBad, PMF.bind_map]
  rfl

end LazySampling

namespace OracleComp

variable {X : Type u} {Y : Type v} {α : Type w}

/-- DRAFT stop. -/
def stopAtTarget (isTarget : X → Bool) : ℕ → OracleComp X Y α → OracleComp X Y (Option X)
  | _, .pure _ => .pure none
  | 0, .liftBind q k =>
    if isTarget q then .pure (some q) else .liftBind q fun a => stopAtTarget isTarget 0 (k a)
  | j + 1, .liftBind q k =>
    .liftBind q fun a => stopAtTarget isTarget (if isTarget q then j else j + 1) (k a)
termination_by structural _ c => c

theorem stopAtTarget_pure (isTarget : X → Bool) (j : ℕ) (a : α) :
    stopAtTarget isTarget j (.pure a : OracleComp X Y α) = .pure none := by
  cases j <;> rfl

theorem stopAtTarget_liftBind_of_target_zero {isTarget : X → Bool} {q : X}
    (hq : isTarget q = true) (k : Y → OracleComp X Y α) :
    stopAtTarget isTarget 0 (.liftBind q k) = .pure (some q) := by
  simp [stopAtTarget, hq]

theorem stopAtTarget_liftBind_of_target_succ {isTarget : X → Bool} {q : X}
    (hq : isTarget q = true) (j : ℕ) (k : Y → OracleComp X Y α) :
    stopAtTarget isTarget (j + 1) (.liftBind q k) =
      .liftBind q fun a => stopAtTarget isTarget j (k a) := by
  simp [stopAtTarget, hq]

theorem stopAtTarget_liftBind_of_not_target {isTarget : X → Bool} {q : X}
    (hq : isTarget q = false) (j : ℕ) (k : Y → OracleComp X Y α) :
    stopAtTarget isTarget j (.liftBind q k) =
      .liftBind q fun a => stopAtTarget isTarget j (k a) := by
  cases j <;> simp [stopAtTarget, hq]

end OracleComp

open LazySampling

variable {σ : Type*} {X : Type u} {Y : Type v}

private theorem toOuterMeasure_le_one {β : Type*} (μ : PMF β) (E : Set β) :
    μ.toOuterMeasure E ≤ 1 :=
  (MeasureTheory.measure_mono (Set.subset_univ E)).trans_eq
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))

private theorem tsum_mul_le_sum {ι : Type*} (μ : PMF ι) (f : ι → ℝ≥0∞) (g : ℕ → ι → ℝ≥0∞)
    (Q : ℕ) (h : ∀ i, f i ≤ ∑ j ∈ Finset.range Q, g j i) :
    ∑' i, μ i * f i ≤ ∑ j ∈ Finset.range Q, ∑' i, μ i * g j i := by
  calc ∑' i, μ i * f i ≤ ∑' i, μ i * ∑ j ∈ Finset.range Q, g j i :=
        tsum_le_tsum fun i => by gcongr; exact h i
    _ = ∑' i, ∑ j ∈ Finset.range Q, μ i * g j i := by simp_rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range Q, ∑' i, μ i * g j i :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

/-- The latched run raises its flag with probability at most the sum, over the indices `j < Q`,
of the probabilities that the run stopped at target query `j` stops at a bad target query with
the flag still lowered. -/
private theorem flag_le_sum_stopAtTarget {α : Type*} (isTarget : X → Bool)
    (isBad : X → σ → Bool) (H : σ → X → PMF (Y × σ)) (c : OracleComp X Y α) :
    ∀ (Q : ℕ) (s : σ), FreeM.CostBoundedWith isTarget (fun _ _ => True) Q c →
      (runState (latchTargetBad isTarget isBad H) c (s, false)).toOuterMeasure
          {p | p.2.2 = true} ≤
        ∑ j ∈ Finset.range Q,
          (runState (latchTargetBad isTarget isBad H) (OracleComp.stopAtTarget isTarget j c)
            (s, false)).toOuterMeasure
              {p | p.2.2 = false ∧ ∃ q, p.1 = some q ∧ isBad q p.2.1 = true} := by
  induction c with
  | pure a =>
    intro Q s _
    rw [runState, PMF.toOuterMeasure_pure_apply, ite_eq_right (by simp)]
    exact zero_le
  | liftBind q k ih =>
    intro Q s hc
    rw [runState_latchTargetBad_liftBind, PMF.toOuterMeasure_bind_apply]
    cases hT : isTarget q with
    | false =>
      have hk := (FreeM.costBoundedWith_liftBind_of_free hT Q).mp hc
      simp_rw [OracleComp.stopAtTarget_liftBind_of_not_target hT,
        runState_latchTargetBad_liftBind, PMF.toOuterMeasure_bind_apply, hT, Bool.false_and]
      exact tsum_mul_le_sum _ _ _ Q fun p => ih p.1 Q p.2 (hk p.1)
    | true =>
      obtain _ | Q := Q
      · exact absurd hc (FreeM.not_costBoundedWith_zero_of_costly hT)
      have hk := (FreeM.costBoundedWith_liftBind_of_costly hT Q).mp hc
      rw [Finset.sum_range_succ', OracleComp.stopAtTarget_liftBind_of_target_zero hT, runState,
        PMF.toOuterMeasure_pure_apply]
      cases hB : isBad q s with
      | false =>
        simp_rw [OracleComp.stopAtTarget_liftBind_of_target_succ hT,
          runState_latchTargetBad_liftBind, PMF.toOuterMeasure_bind_apply, hT, hB,
          Bool.and_false]
        exact (tsum_mul_le_sum (H s q) _ _ Q fun p => ih p.1 Q p.2 (hk p.1)).trans le_self_add
      | true =>
        rw [ite_eq_left ⟨rfl, q, rfl, hB⟩]
        calc _ ≤ (1 : ℝ≥0∞) := by
              rw [← PMF.tsum_coe (H s q)]
              exact tsum_le_tsum fun p =>
                mul_le_of_le_one_right' (toOuterMeasure_le_one _ _)
          _ ≤ _ := le_add_self

/-- DRAFT theorem. -/
theorem plantedQueryGuessing {α R : Type*} (isTarget : X → Bool) (isBad : X → σ → Bool)
    (H S : σ → X → PMF (Y × σ))
    (hS : IdenticalUntilBad {p : σ × Bool | p.2 = true} (latchTargetBad isTarget isBad H)
      (latchTargetBad isTarget isBad S))
    (Q : ℕ) [NeZero Q] (coins : PMF R) (A : R → OracleComp X Y α)
    (hA : ∀ r, FreeM.CostBoundedWith isTarget (fun _ _ => True) Q (A r)) (σ0 : σ) :
    (runCoinsStateful (latchTargetBad isTarget isBad H) coins A (σ0, false)).toOuterMeasure
        {p | p.2.2 = true} ≤
      Q * ((Cslib.Probability.PMF.uniformOfFintype (Fin Q)).bind fun j =>
        runCoinsStateful S coins (fun r => OracleComp.stopAtTarget isTarget j (A r))
          σ0).toOuterMeasure {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true} := by
  set G : Set (Option X × (σ × Bool)) :=
    {p | p.2.2 = false ∧ ∃ q, p.1 = some q ∧ isBad q p.2.1 = true} with hG
  set B : ℕ → R → OracleComp X Y (Option X) := fun j r => OracleComp.stopAtTarget isTarget j (A r)
    with hB
  -- Split the bad event by the index of the stopping target query, coin by coin.
  have h1 : (runCoinsStateful (latchTargetBad isTarget isBad H) coins A (σ0, false)).toOuterMeasure
        {p | p.2.2 = true} ≤
      ∑ j ∈ Finset.range Q,
        (runCoinsStateful (latchTargetBad isTarget isBad H) coins (B j) (σ0, false)).toOuterMeasure
          G := by
    simp only [runCoinsStateful, PMF.toOuterMeasure_bind_apply]
    exact tsum_mul_le_sum coins _ _ Q fun r =>
      flag_le_sum_stopAtTarget isTarget isBad H (A r) Q σ0 (hA r)
  -- Up to the stopping query, the flag is lowered, so the two latched runs agree there.
  have h2 : ∀ j, (runCoinsStateful (latchTargetBad isTarget isBad H) coins (B j)
      (σ0, false)).toOuterMeasure G =
      (runCoinsStateful (latchTargetBad isTarget isBad S) coins (B j) (σ0, false)).toOuterMeasure
        G := by
    intro j
    have hgood := (fundamentalLemmaGamePlaying {p : σ × Bool | p.2 = true}
      (latchTargetBad isTarget isBad H) (latchTargetBad isTarget isBad S) hS (σ0, false)
      (by simp) coins (B j)).1
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ G
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      exact hgood p.1 p.2 (by simp [hp.1])
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  -- Forgetting the flag of the latched simulation gives the simulation itself.
  have h3 : ∀ j, (runCoinsStateful (latchTargetBad isTarget isBad S) coins (B j)
      (σ0, false)).toOuterMeasure G ≤
      (runCoinsStateful S coins (B j) σ0).toOuterMeasure
        {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true} := by
    intro j
    have hmap : (runCoinsStateful (latchTargetBad isTarget isBad S) coins (B j)
        (σ0, false)).map (fun p => (p.1, p.2.1)) = runCoinsStateful S coins (B j) σ0 := by
      rw [runCoinsStateful, runCoinsStateful, PMF.map_bind]
      congr 1
      funext r
      exact map_runState_latchTargetBad isTarget isBad S _ σ0 false
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.measure_mono fun p hp => hp.2
  -- The uniform guess turns the sum over indices into `Q` times an average.
  have h4 : (Q : ℝ≥0∞) * ((Cslib.Probability.PMF.uniformOfFintype (Fin Q)).bind fun j =>
        runCoinsStateful S coins (B j) σ0).toOuterMeasure
          {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true} =
      ∑ j ∈ Finset.range Q, (runCoinsStateful S coins (B j) σ0).toOuterMeasure
        {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true} := by
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, ← mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne Q) (ENNReal.natCast_ne_top Q), one_mul]
    exact Fin.sum_univ_eq_sum_range (fun j => (runCoinsStateful S coins (B j) σ0).toOuterMeasure
      {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true}) Q
  calc _ ≤ _ := h1
    _ = _ := Finset.sum_congr rfl fun j _ => h2 j
    _ ≤ _ := Finset.sum_le_sum fun j _ => h3 j
    _ = _ := h4.symm

end Cslib.Crypto.Framework
