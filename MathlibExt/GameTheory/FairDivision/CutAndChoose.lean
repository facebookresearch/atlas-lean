/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.RobertsonWebb
import Mathlib.MeasureTheory.Measure.Real

/-!
# Cut and choose for two agents

Fair allocations of the cake `[0, 1]` for Robertson–Webb valuations
(`MathlibExt.GameTheory.FairDivision.RobertsonWebb`), and the cut-and-choose protocol for two
agents. An allocation `A` gives agent `i` the piece `A i ⊆ ℝ`, which agent `j` values at
`(V j).measure.real (A i)`. It is proportional when each of the `n` agents values its own
piece at least `1 / n`, and envy-free when no agent values another agent's piece above its
own. The valuations in this file are Robertson–Webb valuations only: probability measures
supported on `[0, 1]` in which every singleton is null, so point masses are excluded; nothing
here is stated for arbitrary normalized additive valuations.

For two agents with Robertson–Webb valuations, an allocation whose two pieces have total
value one to each agent is
proportional if and only if it is envy-free (`isProportional_iff_isEnvyFree_of_fin_two`); the
total-value hypothesis is needed, since two empty pieces are envy-free but not proportional.

Cut and choose (`cutAndChoose`): agent `0` answers the cut query
`cut(0, 1/2)` with the least point `y` such that `[0, y]` is worth `1/2` to it
(`RWValuation.halfCut`). Agent `1` answers the evaluation query `eval(0, y)`, takes `[0, y]`
when that value is at least `1/2` and `(y, 1]` otherwise, and agent `0` receives the other
piece. The two pieces partition the cake, and the allocation is envy-free and proportional
(`cutAndChoose_isEnvyFree`, `cutAndChoose_isProportional`). This file proves correctness
only; it does not count Robertson–Webb queries.

The allocation depends on the valuations only through the two answers
(`cutAndChooseOfAnswers`). Not covered: counting queries in a cost model, an abstract query
oracle, the Dubins–Spanier protocol, and envy-free protocols for three or more agents.

## References

* A. D. Procaccia, *Cake Cutting Algorithms*, in F. Brandt, V. Conitzer, U. Endriss, J. Lang
  and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University
  Press, 2016, Chapter 13: §13.2 (allocations, proportionality and envy-freeness, which
  coincide for two agents), §13.3.1 (cut and choose) and §13.4 (cut and choose with the query
  `cut₁(0, 1/2)` and the query `eval₂(0, y)`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace MathlibExt.GameTheory.FairDivision.RobertsonWebb

/-- An allocation `A` is **proportional** for the valuations `V` when every agent `i` values its
own piece `A i` at least `1 / n`, where `n` is the number of agents. -/
def IsProportional {ι : Type*} [Fintype ι] (V : ι → RWValuation) (A : ι → Set ℝ) : Prop :=
  ∀ i, 1 / (Fintype.card ι : ℝ) ≤ (V i).measure.real (A i)

/-- An allocation `A` is **envy-free** for the valuations `V` when every agent `i` values its
own piece `A i` at least as much as the piece `A j` of every agent `j`. -/
def IsEnvyFree {ι : Type*} (V : ι → RWValuation) (A : ι → Set ℝ) : Prop :=
  ∀ i j, (V i).measure.real (A j) ≤ (V i).measure.real (A i)

/-- The whole cake `[0, 1]` has value one. -/
theorem RWValuation.measureReal_Icc_zero_one (V : RWValuation) :
    V.measure.real (Icc (0 : ℝ) 1) = 1 := by
  have := V.probability
  have h : V.measure.real (Icc (0 : ℝ) 1) + V.measure.real (Icc (0 : ℝ) 1)ᶜ = 1 :=
    probReal_add_probReal_compl measurableSet_Icc
  have h0 : V.measure.real (Icc (0 : ℝ) 1)ᶜ = 0 := by
    simp [MeasureTheory.measureReal_def, V.supported]
  linarith

/-- The closed interval `[x, y]` has the value `V.eval x y` of `(x, y]`, as `{x}` is null; for
`y < x` both are zero. -/
theorem RWValuation.measureReal_Icc (V : RWValuation) (x y : ℝ) :
    V.measure.real (Icc x y) = V.eval x y := by
  have := V.nullSingleton
  by_cases hxy : x ≤ y
  · have hsing : V.measure {x} = 0 := NullSingletonClass.measure_singleton x
    have hU := Icc_union_Ioc_eq_Icc (a := x) (b := x) (c := y) le_rfl hxy
    rw [Icc_self] at hU
    have hdisj : Disjoint ({x} : Set ℝ) (Ioc x y) := by
      rw [disjoint_left]
      rintro a rfl h
      exact lt_irrefl _ (mem_Ioc.mp h).1
    have hadd : V.measure (Icc x y) = V.measure (Ioc x y) := by
      rw [← hU, measure_union hdisj measurableSet_Ioc, hsing, zero_add]
    change (V.measure (Icc x y)).toReal = (V.measure (Ioc x y)).toReal
    rw [hadd]
  · have hIcc : Icc x y = ∅ := Icc_eq_empty hxy
    have hIoc : Ioc x y = ∅ := Ioc_eq_empty (fun h => hxy (le_of_lt h))
    change (V.measure (Icc x y)).toReal = (V.measure (Ioc x y)).toReal
    rw [hIcc, hIoc]

/-- The evaluation query on the whole cake returns one. -/
theorem RWValuation.eval_zero_one (V : RWValuation) : V.eval 0 1 = 1 := by
  exact (V.measureReal_Icc 0 1).symm.trans V.measureReal_Icc_zero_one

/-- **Additivity of evaluation queries.** For `x ≤ y ≤ z`, the values of `(x, y]` and
`(y, z]` add up to the value of `(x, z]`. -/
theorem RWValuation.eval_add_eval (V : RWValuation) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    V.eval x y + V.eval y z = V.eval x z := by
  have := V.probability
  have hdisj : Disjoint (Ioc x y) (Ioc y z) := by
    rw [disjoint_left]
    rintro t ⟨_, hty⟩ ⟨hyt, _⟩
    exact lt_irrefl _ (lt_of_lt_of_le hyt hty)
  have hadd : V.measure (Ioc x y) + V.measure (Ioc y z) = V.measure (Ioc x z) := by
    rw [← measure_union hdisj measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hxy hyz]
  have hfin1 : V.measure (Ioc x y) ≠ ⊤ := measure_ne_top _ _
  have hfin2 : V.measure (Ioc y z) ≠ ⊤ := measure_ne_top _ _
  change (V.measure (Ioc x y)).toReal + (V.measure (Ioc y z)).toReal
    = (V.measure (Ioc x z)).toReal
  rw [← ENNReal.toReal_add hfin1 hfin2, hadd]

/-- **Total value of a partition of the cake.** If `X` and `Y` are disjoint, `Y` is measurable,
and `X ∪ Y = [0, 1]`, then the values of `X` and `Y` add up to one. -/
theorem RWValuation.measureReal_add_measureReal_eq_one (V : RWValuation) {X Y : Set ℝ}
    (hY : MeasurableSet Y) (hXY : Disjoint X Y) (hcover : X ∪ Y = Icc (0 : ℝ) 1) :
    V.measure.real X + V.measure.real Y = 1 := by
  have := V.probability
  have hfinX : V.measure X ≠ ⊤ := measure_ne_top _ _
  have hfinY : V.measure Y ≠ ⊤ := measure_ne_top _ _
  have hadd : V.measure X + V.measure Y = V.measure (Icc (0 : ℝ) 1) := by
    rw [← hcover, measure_union hXY hY]
  change (V.measure X).toReal + (V.measure Y).toReal = 1
  rw [← ENNReal.toReal_add hfinX hfinY, hadd]
  exact V.measureReal_Icc_zero_one

/-- **Proportionality and envy-freeness coincide for two agents** with Robertson–Webb
valuations. For two such agents and an allocation `A` whose two pieces have total value
one to each agent, `A` is proportional if and only if it is envy-free. -/
theorem isProportional_iff_isEnvyFree_of_fin_two (V : Fin 2 → RWValuation) (A : Fin 2 → Set ℝ)
    (hA : ∀ i, (V i).measure.real (A 0) + (V i).measure.real (A 1) = 1) :
    IsProportional V A ↔ IsEnvyFree V A := by
  have hcard : (1 : ℝ) / (Fintype.card (Fin 2) : ℝ) = 1 / 2 := by
    rw [Fintype.card_fin]
    norm_num
  constructor
  · intro hP
    have hP0 := hP 0
    have hP1 := hP 1
    rw [hcard] at hP0 hP1
    have hA0 := hA 0
    have hA1 := hA 1
    change ∀ i j, (V i).measure.real (A j) ≤ (V i).measure.real (A i)
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro hE i
    have h1 := hA i
    have h2 := hE i 0
    have h3 := hE i 1
    rw [hcard]
    linarith

/-- The answer of `V` to the cut query `cut(0, 1/2)`: the least point `y ∈ [0, 1]` such that
`[0, y]` is worth `1/2` (`RWValuation.isLeast_halfCut`). The fallback `0` is never used, as the
whole cake is worth one (`RWValuation.eval_zero_one`). -/
noncomputable def RWValuation.halfCut (V : RWValuation) : ℝ :=
  if h : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (V.eval 0 1) then
    V.cut 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ h
  else 0

/-- `V.halfCut` is the Robertson–Webb cut response for the start `0` and the target `1/2`. -/
theorem RWValuation.halfCut_eq_cut (V : RWValuation)
    (h : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (V.eval 0 1)) :
    V.halfCut = V.cut 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ h := by
  unfold RWValuation.halfCut
  exact dite_eq_left h

/-- `V.halfCut` is the least point `y ∈ [0, 1]` with `V.eval 0 y = 1/2`. -/
theorem RWValuation.isLeast_halfCut (V : RWValuation) :
    IsLeast {z ∈ Icc (0 : ℝ) 1 | V.eval 0 z = 1 / 2} V.halfCut := by
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (V.eval 0 1) :=
    ⟨by norm_num, by rw [V.eval_zero_one]; norm_num⟩
  rw [V.halfCut_eq_cut hmem]
  exact V.cut_spec 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ hmem

/-- Cutting at `V.halfCut` leaves `(V.halfCut, 1]` worth `1/2` as well. -/
theorem RWValuation.eval_halfCut_one (V : RWValuation) : V.eval V.halfCut 1 = 1 / 2 := by
  have hL := V.isLeast_halfCut
  have hmem := hL.1
  obtain ⟨hIcc, heval⟩ := hmem
  have hadd := V.eval_add_eval hIcc.1 hIcc.2
  rw [V.eval_zero_one] at hadd
  linarith

/-- The cut-and-choose allocation from the answers: `y`, agent `0`'s cut
point for the value `1/2` from `0`, and `v`, agent `1`'s value of `[0, y]`. Agent `1` takes
`[0, y]` when `1/2 ≤ v` and `(y, 1]` otherwise; agent `0` gets the other piece. -/
noncomputable def cutAndChooseOfAnswers (y v : ℝ) : Fin 2 → Set ℝ :=
  if 1 / 2 ≤ v then ![Ioc y 1, Icc 0 y] else ![Icc 0 y, Ioc y 1]

/-- **Cut and choose.** Agent `0` cuts at `y = (V 0).halfCut`, so that `[0, y]` and `(y, 1]` are
each worth `1/2` to it; agent `1` evaluates `[0, y]` and chooses as in `cutAndChooseOfAnswers`. -/
noncomputable def cutAndChoose (V : Fin 2 → RWValuation) : Fin 2 → Set ℝ :=
  cutAndChooseOfAnswers (V 0).halfCut ((V 1).eval 0 (V 0).halfCut)

/-- The two cut-and-choose pieces cover the cake. -/
theorem cutAndChoose_union (V : Fin 2 → RWValuation) :
    cutAndChoose V 0 ∪ cutAndChoose V 1 = Icc (0 : ℝ) 1 := by
  have hy := ((V 0).isLeast_halfCut.1).1
  unfold cutAndChoose
  unfold cutAndChooseOfAnswers
  by_cases hc : (1 / 2 : ℝ) ≤ (V 1).eval 0 (V 0).halfCut
  · rw [ite_eq_left hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [union_comm]
    exact Icc_union_Ioc_eq_Icc hy.1 hy.2
  · rw [ite_eq_right hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Icc_union_Ioc_eq_Icc hy.1 hy.2

/-- The two cut-and-choose pieces are disjoint. -/
theorem cutAndChoose_disjoint (V : Fin 2 → RWValuation) :
    Disjoint (cutAndChoose V 0) (cutAndChoose V 1) := by
  have hdisj : ∀ y : ℝ, Disjoint (Icc (0 : ℝ) y) (Ioc y 1) := by
    intro y
    rw [disjoint_left]
    rintro t ⟨_, hty⟩ ⟨hyt, _⟩
    exact lt_irrefl _ (lt_of_lt_of_le hyt hty)
  unfold cutAndChoose
  unfold cutAndChooseOfAnswers
  by_cases hc : (1 / 2 : ℝ) ≤ (V 1).eval 0 (V 0).halfCut
  · rw [ite_eq_left hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (hdisj _).symm
  · rw [ite_eq_right hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hdisj _

/-- **The cutter's guarantee.** Agent `0` values its cut-and-choose piece at exactly `1/2`,
whichever piece agent `1` takes. -/
theorem measureReal_cutAndChoose_zero (V : Fin 2 → RWValuation) :
    (V 0).measure.real (cutAndChoose V 0) = 1 / 2 := by
  unfold cutAndChoose
  unfold cutAndChooseOfAnswers
  by_cases hc : (1 / 2 : ℝ) ≤ (V 1).eval 0 (V 0).halfCut
  · rw [ite_eq_left hc]
    simp only [Matrix.cons_val_zero]
    exact (V 0).eval_halfCut_one
  · rw [ite_eq_right hc]
    simp only [Matrix.cons_val_zero]
    have heval : (V 0).eval 0 (V 0).halfCut = 1 / 2 := ((V 0).isLeast_halfCut.1).2
    exact ((V 0).measureReal_Icc 0 _).trans heval

/-- Each cut-and-choose piece is measurable. -/
theorem measurableSet_cutAndChoose (V : Fin 2 → RWValuation) (i : Fin 2) :
    MeasurableSet (cutAndChoose V i) := by
  have hall : ∀ i, MeasurableSet (cutAndChoose V i) := by
    unfold cutAndChoose
    unfold cutAndChooseOfAnswers
    by_cases hc : (1 / 2 : ℝ) ≤ (V 1).eval 0 (V 0).halfCut
    · rw [ite_eq_left hc]
      simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨measurableSet_Ioc, measurableSet_Icc⟩
    · rw [ite_eq_right hc]
      simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨measurableSet_Icc, measurableSet_Ioc⟩
  exact hall i

/-- **Cut and choose allocates the whole cake.** For each agent, the two cut-and-choose pieces
have total value one. -/
theorem measureReal_cutAndChoose_add (V : Fin 2 → RWValuation) (i : Fin 2) :
    (V i).measure.real (cutAndChoose V 0) + (V i).measure.real (cutAndChoose V 1) = 1 := by
  exact (V i).measureReal_add_measureReal_eq_one (measurableSet_cutAndChoose V 1)
    (cutAndChoose_disjoint V) (cutAndChoose_union V)

/-- **Cut and choose is envy-free.** For any two Robertson–Webb valuations, neither agent
values the other
agent's cut-and-choose piece above its own: the cutter values both pieces at `1/2`, and the
chooser takes a piece worth at least `1/2` to it. -/
theorem cutAndChoose_isEnvyFree (V : Fin 2 → RWValuation) :
    IsEnvyFree V (cutAndChoose V) := by
  have h0 : (V 0).measure.real (cutAndChoose V 0) = 1 / 2 :=
    measureReal_cutAndChoose_zero V
  have hadd0 := measureReal_cutAndChoose_add V 0
  change ∀ i j, (V i).measure.real (cutAndChoose V j)
    ≤ (V i).measure.real (cutAndChoose V i)
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_rfl
  · linarith
  · have hadd1 := measureReal_cutAndChoose_add V 1
    unfold cutAndChoose at hadd1
    unfold cutAndChooseOfAnswers at hadd1
    unfold cutAndChoose
    unfold cutAndChooseOfAnswers
    by_cases hc : (1 / 2 : ℝ) ≤ (V 1).eval 0 (V 0).halfCut
    · rw [ite_eq_left hc] at hadd1 ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hadd1 ⊢
      have hIcc := (V 1).measureReal_Icc 0 (V 0).halfCut
      linarith
    · rw [ite_eq_right hc] at hadd1 ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hadd1 ⊢
      have hIcc := (V 1).measureReal_Icc 0 (V 0).halfCut
      linarith
  · exact le_rfl

/-- **Cut and choose is proportional.** For any two Robertson–Webb valuations, each agent
values its cut-and-choose piece at least `1/2`. -/
theorem cutAndChoose_isProportional (V : Fin 2 → RWValuation) :
    IsProportional V (cutAndChoose V) := by
  exact (isProportional_iff_isEnvyFree_of_fin_two V (cutAndChoose V)
    (measureReal_cutAndChoose_add V)).mpr (cutAndChoose_isEnvyFree V)

end MathlibExt.GameTheory.FairDivision.RobertsonWebb
