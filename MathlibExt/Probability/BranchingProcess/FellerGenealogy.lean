/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BranchingProcess.FellerDiffusion
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.DeriveCountable

/-!
# Finite cuts of a branching genealogy

A forest records the parent of each lineage at every cut, not just the number at each cut.
Forward branching and pruning give two constructions: exponential family masses for a Feller
branching diffusion, and Kendall's one-founder offspring law for a linear birth–death process.
A third construction is the inhomogeneous Yule forest. Its clock integrates the birth rate of
one lineage, not the total rate of the whole forest.

Source: C. J. Burden and R. C. Griffiths, *Coalescence and sampling distributions for Feller
diffusions*, Theoretical Population Biology 155 (2024), 67–76, §5, Lemma 2 and Theorem 3;
[arXiv:2210.12894v2](https://arxiv.org/abs/2210.12894v2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal

namespace MathlibExt.Probability.FellerGenealogy

open FellerBranchingDiffusion LinearBirthDeath

/-- Per-lineage birth rate at distance `s > 0` from the observation; at zero drift it is
`1/s`. The value at `s = 0` is totalized, not a finite terminal intensity. -/
noncomputable def birthRate (α s : ℝ) : ℝ :=
  (growth (-α) s)⁻¹

/-- Death rate of the unpruned birth–death process used at cutoff lag `s > 0`. -/
noncomputable def deathRate (α s : ℝ) : ℝ :=
  birthRate α s * exp (-α * s)

/-- Equation (19) off criticality. -/
theorem birthRate_of_ne {α : ℝ} (hα : α ≠ 0) (s : ℝ) :
    birthRate α s = α / (1 - exp (-α * s)) := by
  simp only [birthRate, growth, neg_ne_zero.mpr hα, ↓reduceIte, inv_div]
  rw [← neg_sub (1 : ℝ)]
  exact neg_div_neg_eq _ _

/-- At criticality both running rates equal the reciprocal lag. -/
theorem critical_rates (s : ℝ) : birthRate 0 s = 1 / s ∧ deathRate 0 s = 1 / s := by
  simp [deathRate, birthRate, growth, one_div]

/-- Both rates are positive for either sign of the drift and for positive lag. -/
theorem rates_pos (α : ℝ) {s : ℝ} (hs : 0 < s) : 0 < birthRate α s ∧ 0 < deathRate α s := by
  have h : 0 < birthRate α s := inv_pos.mpr (growth_pos _ hs)
  exact ⟨h, mul_pos h (exp_pos _)⟩

/-- The running rates have drift `α` and death-to-birth ratio `exp (-α*s)`. -/
theorem rates_parameters (α : ℝ) {s : ℝ} (hs : 0 < s) :
    birthRate α s - deathRate α s = α ∧ deathRate α s / birthRate α s = exp (-α * s) := by
  obtain ⟨hb, _⟩ := rates_pos α hs
  refine ⟨?_, by simp [deathRate, hb.ne']⟩
  by_cases ha : α = 0
  · subst α
    rw [(critical_rates s).1, (critical_rates s).2, sub_self]
  · have he : exp (-α * s) ≠ 1 := fun h =>
      (mul_ne_zero (neg_ne_zero.mpr ha) hs.ne') ((exp_eq_one_iff _).mp h)
    rw [deathRate, ← mul_one_sub, birthRate_of_ne ha, div_mul_cancel₀ _ (sub_ne_zero.mpr he.symm)]

/-- Off criticality the drift and ratio determine both rates; at criticality those two
conditions alone do not determine their common value. -/
theorem rates_unique {α s b d : ℝ} (ha : α ≠ 0) (hs : 0 < s) (hb : 0 < b)
    (hgap : b - d = α) (hratio : d / b = exp (-α * s)) :
    b = birthRate α s ∧ d = deathRate α s := by
  have hd := (div_eq_iff hb.ne').mp hratio
  have he : 1 - exp (-α * s) ≠ 0 := sub_ne_zero.mpr fun h =>
    (mul_ne_zero (neg_ne_zero.mpr ha) hs.ne') ((exp_eq_one_iff _).mp h.symm)
  have h : b = birthRate α s := by
    rw [birthRate_of_ne ha, eq_div_iff he]
    linarith [hd]
  exact ⟨h, by rw [deathRate, ← h, mul_comm]; exact hd⟩

/-- Kendall's surviving-lineage intensity at the cutoff `T = t-s` does not depend on
`s`. The extinction probability uses the *remaining* BD time `t-s-u`. -/
theorem effective_birthRate (α : ℝ) {s t u : ℝ} (hs : 0 < s) (hu : u ≤ t - s) :
    birthRate α s * (1 - extinctionProb (birthRate α s) (deathRate α s) (t - s - u)) =
      birthRate α (t - u) := by
  have htu : 0 < t - u := by linarith
  by_cases ha : α = 0
  · subst α
    rw [(critical_rates s).1, (critical_rates s).2, (critical_rates (t-u)).1]
    simp only [extinctionProb, ↓reduceIte]
    field_simp [hs.ne', htu.ne', show s + (t-s-u) ≠ 0 by linarith]
    ring
  · set b := birthRate α s
    set d := deathRate α s
    have hgap : b - d = α := (rates_parameters α hs).1
    have hb : 0 < b := (rates_pos α hs).1
    have hbd : b ≠ d := fun h => ha (by rw [← hgap, h, sub_self])
    have hratio : d = exp (-α*s) * b := (div_eq_iff hb.ne').mp (rates_parameters α hs).2
    have e := exp_pos (α*(t-s-u))
    have he : exp (-α*(t-u)) ≠ 1 := fun h =>
      (mul_ne_zero (neg_ne_zero.mpr ha) htu.ne') ((exp_eq_one_iff _).mp h)
    have hex : exp (-α*(t-u)) * exp (α*(t-s-u)) = exp (-α*s) := by
      rw [← exp_add]; congr 1; ring
    have hden : b * exp (α*(t-s-u)) - d ≠ 0 := by
      rw [hratio, ← hex]
      intro h
      apply he
      apply (mul_left_cancel₀ (mul_ne_zero hb.ne' e.ne'))
      nlinarith
    simp only [extinctionProb, hbd, ↓reduceIte, hgap]
    rw [birthRate_of_ne ha, eq_div_iff (sub_ne_zero.mpr he.symm)]
    field_simp [hden]
    have hrel := hratio.trans (by rw [← hex] : _ = (exp (-α*(t-u)) * exp (α*(t-s-u))) * b)
    generalize exp (α*(t-s-u)) = E at hrel ⊢
    simp only [neg_mul] at hrel ⊢
    generalize exp (-(α*(t-u))) = F at hrel ⊢
    rw [← hgap]
    linear_combination (b - d) * hrel

/-- At any finite drift the single-lineage birth intensity diverges on approach to the
observation. There is no infinite count at an individual strictly earlier time. -/
theorem tendsto_birthRate_terminal (α t : ℝ) :
    Tendsto (fun u => birthRate α (t-u)) (𝓝[<] t) atTop := by
  have h : Tendsto (fun u : ℝ => t-u) (𝓝[<] t) (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := t)).sub
      (show Tendsto id (𝓝[<] t) (𝓝 t) from nhdsWithin_le_nhds)
  apply Filter.Tendsto.inv_tendsto_nhdsGT_zero
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [Function.comp_def] using (hasDerivAt_growth_zero (-α)).continuousAt.tendsto.comp h
  · filter_upwards [self_mem_nhdsWithin] with u hu using growth_pos _ (sub_pos.mpr hu)

/-- At positive lag the noncritical rates converge to the specified critical rates from
both sides. The ratio and difference equations alone would not determine this value. -/
theorem tendsto_rates_critical {s : ℝ} (hs : 0 < s) :
    Tendsto (fun α => birthRate α s) (𝓝[≠] 0) (𝓝 (1/s)) ∧
    Tendsto (fun α => deathRate α s) (𝓝[≠] 0) (𝓝 (1/s)) := by
  have hder : HasDerivAt (fun a : ℝ => 1 - exp (-a * s)) s 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).neg.mul_const s).exp).const_sub 1)
  have hsl := hder.tendsto_slope_zero.inv₀ hs.ne'
  have hb : Tendsto (fun α => birthRate α s) (𝓝[≠] 0) (𝓝 (1/s)) := by
    refine (show Tendsto _ _ (𝓝 (1/s)) by simpa [one_div] using hsl).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [birthRate_of_ne (show a ≠ 0 from ha)]
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨hb, ?_⟩
  have hex : Continuous (fun a : ℝ => exp (-a * s)) := by fun_prop
  simpa [deathRate] using hb.mul (hex.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] 0 ≤ 𝓝 (0 : ℝ)))

/-- An ordered forest at a finite sequence of cuts. `cons children rest` is one root
with its forest of children at the next cut, followed by its siblings. `cons nil nil` is
one tip. Ordering independent siblings is just an enumeration; their laws are exchangeable. -/
inductive CutForest where
  | nil
  | cons (children rest : CutForest)
  deriving DecidableEq, Countable

namespace CutForest

instance : MeasurableSpace CutForest := ⊤
instance : DiscreteMeasurableSpace CutForest := inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)

/-- Place the roots of two forests side by side, retaining all parent–child relations. -/
def append : CutForest → CutForest → CutForest
  | nil, g => g
  | cons c f, g => cons c (append f g)

/-- Insert a parent at the preceding cut only if a descendant survives. -/
def parent : CutForest → CutForest
  | nil => nil
  | cons c f => cons (cons c f) nil

/-- The number of lineages at cut `k`; cut zero counts roots. -/
def width : CutForest → ℕ → ℕ
  | nil, _ => 0
  | cons _ f, 0 => 1 + width f 0
  | cons c f, k+1 => width c k + width f (k+1)

/-- A forest of `n` tips. -/
def tips : ℕ → CutForest
  | 0 => nil
  | n+1 => cons nil (tips n)

/-- Counting lineages after juxtaposition adds their counts at the same cut. -/
theorem width_append (f g : CutForest) (k : ℕ) :
    (f.append g).width k = f.width k + g.width k := by
  induction f with
  | nil => simp [append, width]
  | cons c f _ ih => cases k <;> simp [append, width, ih, Nat.add_assoc]

/-- Counting the roots of `n` tips recovers `n`. -/
@[simp] theorem width_tips (n : ℕ) : (tips n).width 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tips, width, ih, Nat.add_comm]

end CutForest

open CutForest

/-- Concatenate `n` independent copies of a random forest. Zero founders give the empty
forest, irrespective of the descendant law. -/
noncomputable def forestPower (μ : Measure CutForest) : ℕ → Measure CutForest
  | 0 => .dirac .nil
  | n+1 => ((μ.prod (forestPower μ n)).map fun p => p.1.append p.2)

/-- An independent forest of unbranched tips is deterministic at every founder count. -/
theorem forestPower_tip (n : ℕ) : forestPower (.dirac (tips 1)) n = .dirac (tips n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forestPower, ih, Measure.dirac_prod_dirac, Measure.map_dirac' (measurable_of_countable _)]
    rfl

/-- Genealogy of initial mass `x` at cuts `u :: cuts`, retaining precisely the families with
positive mass at the common observation `t`. Used on strictly increasing cuts before `t`.
Over a positive interval the Feller kernel with diffusion coefficient `1/2` has a Poisson
number of families, each with independent exponential mass (`erlang 1`). Recursion branches
those masses independently; an empty descendant forest never contributes a parent. -/
noncomputable def fellerForest (α t : ℝ) : List ℝ → ℝ → ℝ≥0 → Measure CutForest
  | [], u, x => (poissonMeasure (clusterMean (1/2) α (t-u) * x).toNNReal).map tips
  | v :: vs, u, x =>
    let mass := erlang 1 (clusterRate (1/2) α (v-u))
    let children := mass.bind (fellerForest α t vs v)
    (poissonMeasure (clusterMean (1/2) α (v-u) * x).toNNReal).bind
      (forestPower (children.map parent))

private theorem prob_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] {f : A → Measure B} (hf : Measurable f)
    (h : ∀ a, IsProbabilityMeasure (f a)) : IsProbabilityMeasure (μ.bind f) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hf.aemeasurable]
  simp [fun a => (h a).measure_univ]

private theorem prob_power (μ : Measure CutForest) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (forestPower μ n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    apply (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
    infer_instance

private theorem measurable_poissonRate : Measurable (poissonMeasure : ℝ≥0 → Measure ℕ) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [poissonMeasure, Measure.sum_apply _ hA, smul_apply, smul_eq_mul]
  fun_prop

/-- The finite-cut Feller forest depends measurably on its starting mass, including at zero. -/
theorem measurable_fellerForest (α t u : ℝ) (cuts : List ℝ) :
    Measurable (fellerForest α t cuts u) := by
  have h (v : ℝ) : Measurable (fun x : ℝ≥0 =>
      poissonMeasure (clusterMean (1/2) α (v-u) * x).toNNReal) := measurable_poissonRate.comp (by
    fun_prop)
  cases cuts with
  | nil => exact (Measure.measurable_map _ Measurable.of_discrete).comp (h t)
  | cons v vs => exact (Measure.measurable_bind' Measurable.of_discrete).comp (h v)

/-- On chronological cuts before the observation the Feller forest has total mass one,
including its probability of being empty. -/
theorem isProbabilityMeasure_fellerForest (α t : ℝ) (cuts : List ℝ) (u : ℝ) (x : ℝ≥0)
    (hc : (u :: cuts).Pairwise (· < ·)) (hu : u < t) (ht : ∀ v ∈ cuts, v < t) :
    IsProbabilityMeasure (fellerForest α t cuts u x) := by
  induction cuts generalizing u x with
  | nil =>
    exact (Measure.isProbabilityMeasure_map_iff (f := tips) Measurable.of_discrete.aemeasurable).2
      inferInstance
  | cons v vs ih =>
    have hΔ : 0 < v-u := sub_pos.mpr ((List.pairwise_cons.mp hc).1 v (by simp))
    have hdr : 0 < clusterRate (1/2) α (v-u) := by
      have := growth_pos α hΔ
      unfold clusterRate
      positivity
    have hmass : IsProbabilityMeasure (erlang 1 (clusterRate (1/2) α (v-u))) := by
      simp only [erlang, one_ne_zero, ↓reduceIte, Nat.cast_one]
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2
        (isProbabilityMeasure_gammaMeasure zero_lt_one hdr)
    apply prob_bind _ Measurable.of_discrete
    intro n
    have hsub := prob_bind (erlang 1 (clusterRate (1/2) α (v-u)))
      (measurable_fellerForest α t v vs) (fun y => ih v y (List.pairwise_cons.mp hc).2
        (ht _ (by simp)) (fun w hw => ht w (by simp [hw])))
    have := (Measure.isProbabilityMeasure_map_iff (f := parent)
      Measurable.of_discrete.aemeasurable).2 hsub
    exact prob_power _ n

/-- The forest of a single birth–death founder at cuts `u :: cuts`, pruned at `T`.
At a cut, the `n` descendants have Kendall's one-founder law and branch independently.
At the last cut only survival to `T` matters. The last cut may equal `T` itself. -/
noncomputable def bdFounder (b d T : ℝ) : List ℝ → ℝ → Measure CutForest
  | [], u => Measure.sum fun n : ℕ => ENNReal.ofReal (prob b d (T-u) n) •
      Measure.dirac (if n = 0 then nil else tips 1)
  | v :: vs, u => Measure.sum fun n : ℕ => ENNReal.ofReal (prob b d (v-u) n) •
      (forestPower (bdFounder b d T vs v) n).map parent

/-- One lineage's no-split probability on the integrated Yule clock. On an ordered
interval with nonnegative integrable rate the clamp is inactive. -/
noncomputable def clockSuccess (rate : ℝ → ℝ) (u v : ℝ) : unitInterval :=
  ⟨exp (-max 0 (∫ w in u..v, rate w)), (exp_pos _).le,
    exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩

/-- The forest of one pure-birth lineage at cuts `u :: cuts`. Between successive cuts
one lineage produces a shifted geometric number with success probability `exp (-∫ rate)`;
this is a unit-rate Yule process on the integrated single-lineage clock. For totality
a negative integral is clamped to zero; the clock is used for nonnegative integrable rates. -/
noncomputable def yuleFounder (rate : ℝ → ℝ) : List ℝ → ℝ → Measure CutForest
  | [], _ => .dirac (tips 1)
  | v :: vs, u =>
    (geometricMeasure (clockSuccess rate u v)).bind fun n =>
      (forestPower (yuleFounder rate vs v) (n+1)).map parent

/-- At a single later cut the ordered genealogy of one lineage is the shifted geometric
law on its actual child forests (a root with `n+1` tips), not a law on arbitrary counts. -/
theorem yuleFounder_one_cut (rate : ℝ → ℝ) (u v : ℝ) :
    yuleFounder rate [v] u = (geometricMeasure (clockSuccess rate u v)).map
      (fun n => parent (tips (n+1))) := by
  simp only [yuleFounder, forestPower_tip, Measure.map_dirac' Measurable.of_discrete]
  exact Measure.bind_dirac_eq_map _ Measurable.of_discrete

/-- Mix independent surviving founder trees over the Feller founder count at time zero.
For `t > 0` and initial mass `x`, its Poisson mean is `x * clusterMean (1/2) α t`.
This is the unconditioned forest: zero founders give an empty forest. -/
noncomputable def poissonForest (α t : ℝ) (x : ℝ≥0) (μ : Measure CutForest) :
    Measure CutForest :=
  (poissonMeasure (clusterMean (1/2) α t * x).toNNReal).bind (forestPower μ)

/-- The number at a last cut `v > 0`, conditional on positive mass at the observation `t`.
The conditioning is on the same two-cut forest, not on the unpruned population at `v`.
Used for `v < t` and positive initial mass. -/
noncomputable def survivingWidthLaw (α t : ℝ) (x : ℝ≥0) (v : ℝ) : Measure ℕ :=
  (cond (fellerForest α t [v] 0 x) {f | f ≠ nil}).map (fun f => f.width 1)

end MathlibExt.Probability.FellerGenealogy
