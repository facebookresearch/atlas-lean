/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BranchingProcess.FellerGenealogy
import MathlibExt.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for Feller genealogies

Check family relationships as well as cut widths. Distinguish a critical reconstructed
intensity before the cutoff from the birth rate of the unpruned process at that cutoff.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open MathlibExt.Probability MathlibExt.Probability.FellerGenealogy
open CutForest

namespace MathlibExtTest.Probability.FellerGenealogy

-- These histories agree in both cut widths but not even in their unordered family sizes:
-- one has a family of three and a singleton, the other two pairs.
private def threeAndOne : CutForest := (parent (tips 3)).append (parent (tips 1))
private def twoAndTwo : CutForest := (parent (tips 2)).append (parent (tips 2))

example : threeAndOne.width 0 = 2 ∧ twoAndTwo.width 0 = 2 ∧
    threeAndOne.width 1 = 4 ∧ twoAndTwo.width 1 = 4 ∧ threeAndOne ≠ twoAndTwo := by decide

-- Pruning an extinct family deletes its parent rather than recording a spurious tip.
example : (parent nil).append (parent (tips 2)) = parent (tips 2) := rfl

-- A single surviving family may split again; it may not disappear at the intermediate cut.
example : (parent (parent (tips 2))).width 1 = 1 ∧ (parent (parent (tips 2))).width 2 = 2 := by
  decide

-- Extinction at time t has positive probability; keeping zero founders produces no tips.
example (μ : Measure CutForest) : forestPower μ 0 = Measure.dirac nil := rfl

-- At the BD observation time a single extant individual is certainly a tip.
example (b d T : ℝ) : bdFounder b d T [] T = Measure.dirac (tips 1) := by
  ext A hA
  rw [bdFounder, Measure.sum_apply _ hA, tsum_eq_single 1]
  · simp [LinearBirthDeath.prob_zero_time]
  · intro n hn
    simp [LinearBirthDeath.prob_zero_time, hn]

-- After survival conditioning in the critical case the rate depends on the distance to t,
-- not just the fixed cutoff lag (here s = 1, t = 4, u = 2).
/-- The critical two-cut reconstruction has not yet reached its unpruned rate. -/
public theorem critical_before_cutoff :
    birthRate 0 1 * (1 - LinearBirthDeath.extinctionProb 1 1 (4-1-2)) = 1/2 ∧
    birthRate 0 1 ≠ 1/2 := by
  norm_num [(critical_rates 1).1, LinearBirthDeath.extinctionProb]

-- Off criticality the running death rate may exceed the birth rate; both are positive.
example : 0 < birthRate (-1) 2 ∧ birthRate (-1) 2 < deathRate (-1) 2 := by
  have hp := rates_pos (-1) (by norm_num : (0:ℝ) < 2)
  have hg := (rates_parameters (-1) (by norm_num : (0:ℝ) < 2)).1
  exact ⟨hp.1, by linarith⟩

example : deathRate 1 2 < birthRate 1 2 := by
  have hg := (rates_parameters 1 (by norm_num : (0:ℝ) < 2)).1
  linarith

-- A Feller forest with no intermediate cut counts precisely the surviving Poisson founders.
example (x : ℝ≥0) : fellerForest 0 1 [] 0 x = (poissonMeasure (2*x)).map tips := by
  simp only [fellerForest, FellerBranchingDiffusion.clusterMean, FellerBranchingDiffusion.growth,
    ↓reduceIte, sub_zero, exp_zero, mul_one]
  congr 2
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  ring

-- At unit elapsed time with constant rate log 2, the conditional two-cut forest with
-- one root and exactly two children has probability 1/4, not a count-only condition.
private theorem parent_tips_eq_two (n : ℕ) : parent (tips (n+1)) = parent (tips 2) ↔ n = 1 := by
  have hw (j : ℕ) : (parent (tips (j+1))).width 1 = j+1 := by
    change (1 + (tips j).width 0) + 0 = j+1
    simp [Nat.add_comm]
  refine ⟨fun h => ?_, fun h => by subst n; rfl⟩
  have hwidth := congrArg (fun f : CutForest => f.width 1) h
  change (parent (tips (n+1))).width 1 = (parent (tips (1+1))).width 1 at hwidth
  rw [hw, hw] at hwidth
  omega

example : yuleFounder (fun _ => log 2) [1] 0 {parent (tips 2)} = 1/4 := by
  let p : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  have hp : p ≠ 0 := fun h => by
    have := congrArg (fun z : unitInterval => (z : ℝ)) h
    norm_num [p] at this
  have hclock : clockSuccess (fun _ => log 2) 0 1 = p := by
    apply Subtype.ext
    simp [clockSuccess, p, max_eq_right (log_nonneg (by norm_num : (1:ℝ) ≤ 2)), exp_neg,
      exp_log (by norm_num : (0:ℝ) < 2), one_div]
  have hpre : (fun n : ℕ => parent (tips (n+1))) ⁻¹' {parent (tips 2)} = {1} := by
    ext n; exact parent_tips_eq_two n
  rw [yuleFounder_one_cut, hclock, Measure.map_apply Measurable.of_discrete
    (measurableSet_singleton _), hpre, geometricMeasure_singleton hp]
  norm_num [p, ENNReal.ofReal_div_of_pos]
-- A pure-birth lineage with no later cuts remains a single tip, for any clock.
example (r : ℝ → ℝ) : yuleFounder r [] 0 = Measure.dirac (tips 1) := rfl

-- Deleting the inserted middle cut must reattach each grandchild to its own founder.
private def refined : CutForest :=
  (parent ((parent (tips 2)).append (parent (tips 1)))).append (parent (parent (tips 1)))

example : eraseLayer 1 refined = threeAndOne ∧
    (eraseLayer 1 refined).width 0 = 2 ∧ (eraseLayer 1 refined).width 1 = refined.width 2 ∧
    refined.width 1 = 3 ∧ refined.width 2 = 4 ∧ eraseLayer 1 refined ≠ nil := by decide

example : eraseLayer 2 refined = (parent (tips 2)).append (parent (tips 1)) ∧
    eraseLayer 1 nil = nil := by decide

-- Independently sample the exponential family mass, then the Poisson families it founds.
-- This is the one potential family in the critical single-cut calculation below.
private noncomputable def family : Measure CutForest :=
  ((FellerBranchingDiffusion.erlang 1 2).bind (fellerForest 0 2 [] 1)).map parent

private lemma critical_oneStep (y : ℝ≥0) :
    fellerForest 0 2 [] 1 y = (poissonMeasure (2*y)).map tips := by
  simp only [fellerForest, FellerBranchingDiffusion.clusterMean, FellerBranchingDiffusion.growth,
    ↓reduceIte]
  congr 2
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  norm_num

private lemma critical_cut : fellerForest 0 2 [1] 0 1 =
    (poissonMeasure 2).bind (forestPower family) := by
  norm_num [fellerForest, FellerBranchingDiffusion.clusterMean,
    FellerBranchingDiffusion.clusterRate, FellerBranchingDiffusion.growth, family]

private lemma parent_tips_injective : Function.Injective (fun n => parent (tips n)) := by
  have hw (n : ℕ) : (parent (tips n)).width 1 = n := by
    cases n with
    | zero => rfl
    | succ n => change (1 + (tips n).width 0) + 0 = n+1; simp [Nat.add_comm]
  intro n m h
  simpa only [hw] using congrArg (fun f : CutForest => f.width 1) h

private lemma family_prob (k : ℕ) :
    family {parent (tips k)} = ENNReal.ofReal ((1/2 : ℝ)^(k+1)) := by
  unfold family
  rw [Measure.map_bind (measurable_fellerForest 0 2 1 []).aemeasurable
    Measurable.of_discrete.aemeasurable, Measure.bind_apply (measurableSet_singleton _) (by
      exact ((Measure.measurable_map parent Measurable.of_discrete).comp
        (measurable_fellerForest 0 2 1 [])).aemeasurable)]
  simp_rw [critical_oneStep, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have he (y : ℝ≥0) : ((poissonMeasure (2*y)).map (parent ∘ tips)) {parent (tips k)} =
      ENNReal.ofReal (exp (-(2*(y:ℝ))) * (2*(y:ℝ))^k / k.factorial) := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre : (parent ∘ tips) ⁻¹' {parent (tips k)} = {k} := by
      ext n; exact parent_tips_injective.eq_iff
    rw [hpre, poissonMeasure_singleton]
    norm_cast
  simp_rw [he]
  simp only [FellerBranchingDiffusion.erlang, one_ne_zero, ↓reduceIte, Nat.cast_one]
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  have hae := ae_nonneg_gammaMeasure 1 2
  have h : (fun y : ℝ => ENNReal.ofReal
      (exp (-(2*(y.toNNReal:ℝ))) * (2*(y.toNNReal:ℝ))^k / k.factorial)) =ᵐ[gammaMeasure 1 2]
      fun y => ENNReal.ofReal ((2^k / k.factorial) * (y^k * exp (-(2*y)))) := by
    filter_upwards [hae] with y hy
    rw [Real.coe_toNNReal _ hy, mul_pow]; congr 1; ring
  rw [lintegral_congr_ae h, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_pow_mul_exp_neg_mul_gammaMeasure (a := 1) (b := 2) (c := 2) (by norm_num)
      (by norm_num) (by norm_num) k).const_mul _)]
  · rw [integral_const_mul, integral_pow_mul_exp_neg_mul_gammaMeasure (by norm_num) (by norm_num)
      (by norm_num)]
    congr 1
    norm_num [Real.rpow_add (by norm_num : (0:ℝ) < 4), Real.rpow_natCast]
    rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ, div_pow]
    field_simp
    ring
  · filter_upwards [hae] with y hy using by positivity

private lemma family_normalized : IsProbabilityMeasure family := by
  have hmass : IsProbabilityMeasure (FellerBranchingDiffusion.erlang 1 2) := by
    simp only [FellerBranchingDiffusion.erlang, one_ne_zero, ↓reduceIte, Nat.cast_one]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2
      (isProbabilityMeasure_gammaMeasure zero_lt_one (by norm_num))
  apply (Measure.isProbabilityMeasure_map_iff (f := parent) Measurable.of_discrete.aemeasurable).2
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (measurable_fellerForest 0 2 1 []).aemeasurable]
  have h (y : ℝ≥0) : fellerForest 0 2 [] 1 y Set.univ = 1 :=
    (isProbabilityMeasure_fellerForest _ _ _ _ _ (by simp) (by norm_num) (by simp)).measure_univ
  simp [h]

private lemma append_nil_iff (a b : CutForest) : a.append b = nil ↔ a = nil ∧ b = nil := by
  cases a <;> simp [append]

private lemma append_one_iff (a b c : CutForest) : a.append b = cons c nil ↔
    (a = nil ∧ b = cons c nil) ∨ (a = cons c nil ∧ b = nil) := by
  cases a <;> simp [append, append_nil_iff, and_assoc]

private lemma power_step (n : ℕ) (c : CutForest) :
    forestPower family (n+1) {cons c nil} = family {nil} * forestPower family n {cons c nil} +
      family {cons c nil} * forestPower family n {nil} := by
  have := family_normalized
  have := isProbabilityMeasure_forestPower family n
  have hpre : (fun p : CutForest × CutForest => p.1.append p.2) ⁻¹' {cons c nil} =
      ({nil} ×ˢ {cons c nil}) ∪ ({cons c nil} ×ˢ {nil}) := by
    ext p; exact append_one_iff _ _ _
  rw [forestPower, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre,
    measure_union (by simp) (by measurability),
    Measure.prod_prod, Measure.prod_prod]

private lemma power_zero_tips (n : ℕ) : forestPower family n {nil} = (1/2 : ENNReal)^n := by
  have := family_normalized
  induction n with
  | zero => simp [forestPower]
  | succ n ih =>
    have := isProbabilityMeasure_forestPower family n
    have hpre : (fun p : CutForest × CutForest => p.1.append p.2) ⁻¹' {nil} = {nil} ×ˢ {nil} := by
      ext p; exact append_nil_iff _ _
    rw [forestPower, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      hpre, Measure.prod_prod, ih]
    have h := family_prob 0
    change family {nil} = _ at h
    rw [h]
    norm_num [ENNReal.ofReal_div_of_pos, pow_succ, mul_comm]

private lemma power_two_tips (n : ℕ) : forestPower family (n+1) {parent (tips 2)} =
    (n+1 : ℕ) * (1/2 : ENNReal)^n * (1/8 : ENNReal) := by
  have h0 := family_prob 0
  change family {nil} = _ at h0
  have h2 := family_prob 2
  norm_num [ENNReal.ofReal_div_of_pos] at h0 h2
  induction n with
  | zero =>
    rw [show parent (tips 2) = cons (tips 2) nil from rfl, power_step]
    change family {cons (tips 2) nil} = _ at h2
    simp [forestPower, h2]
  | succ n ih =>
    rw [show parent (tips 2) = cons (tips 2) nil from rfl, power_step, power_zero_tips]
    change forestPower family (n+1) {cons (tips 2) nil} = _ at ih
    change family {cons (tips 2) nil} = _ at h2
    rw [h0, h2, ih, pow_succ]
    push_cast
    simp only [one_div]
    ring

/-- In the critical diffusion of unit initial mass observed at `2`, the unconditioned
probability of one root with two children at cut `1` is `exp(-1)/4`. Calculated from
the Feller Poisson–Erlang families, without a pure-birth identification. -/
public theorem critical_one_root_two_children :
    fellerForest 0 2 [1] 0 1 {parent (tips 2)} = ENNReal.ofReal (exp (-1) / 4) := by
  rw [critical_cut, Measure.bind_apply (measurableSet_singleton _)
    Measurable.of_discrete.aemeasurable,
    lintegral_countable', tsum_eq_zero_add' (hf := CompleteLattice.summable)]
  have hz : forestPower family 0 {parent (tips 2)} = 0 := by
    simp [forestPower, tips, parent]
  rw [hz, zero_mul, zero_add]
  have hterm (n : ℕ) : (forestPower family (n+1)) {parent (tips 2)} * poissonMeasure 2 {n+1} =
      ENNReal.ofReal ((exp (-2)/4) * (1 / (n.factorial:ℝ))) := by
    rw [power_two_tips, poissonMeasure_singleton]
    have hp : ((n+1:ℕ) : ENNReal) * (1/2 : ENNReal)^n * (1/8 : ENNReal) =
        ENNReal.ofReal (((n:ℝ)+1) * (1/2 : ℝ)^n * (1/8)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num [ENNReal.ofReal_div_of_pos]
    rw [hp, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast [Nat.factorial_succ]
    rw [pow_succ, div_pow]
    field_simp
    ring
  simp_rw [hterm]
  have hs : HasSum (fun k : ℕ => (1 / (k.factorial:ℝ))) (exp 1) := by
    simpa [exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hs.mul_left _).summable,
    (hs.mul_left _).tsum_eq]
  congr 1
  rw [div_mul_eq_mul_div, ← exp_add]
  norm_num

-- A deterministic history on [0,2]: one founder bifurcates at time 1 and neither
-- daughter ever bifurcates. Encode the same tree on arbitrarily many observation cuts.
private def track : ℕ → CutForest
  | 0 => nil
  | n+1 => cons (track n) nil

private def twins : ℕ → CutForest
  | 0 => nil
  | n+1 => cons (track n) (cons (track n) nil)

private noncomputable def descendants : List ℝ → CutForest
  | [] => nil
  | v :: vs => if 1 ≤ v then twins (vs.length+1) else cons (descendants vs) nil

private theorem append_empty (f : CutForest) : f.append nil = f := by
  induction f with
  | nil => rfl
  | cons c f _ ih => simp [append, ih]

private theorem track_shape (n : ℕ) : AtDepth n (track (n+1)) := by
  induction n with
  | zero => simp [track, AtDepth]
  | succ n ih => simpa [track, AtDepth] using ih

private theorem twins_shape (n : ℕ) : AtDepth n (twins (n+1)) := by
  cases n with
  | zero => simp [twins, track, AtDepth]
  | succ n => simpa [twins, track, AtDepth] using track_shape n

private theorem desc_shape (l : List ℝ) : AtDepth l.length (cons (descendants l) nil) := by
  induction l with
  | nil => simp [descendants, AtDepth]
  | cons v vs ih =>
    by_cases h : 1 ≤ v
    · have hn : twins (vs.length+1) ≠ nil := by simp [twins]
      simp [descendants, h, AtDepth, twins_shape, hn]
    · simpa [descendants, h, AtDepth] using ih

private theorem erase_tracks (i n : ℕ) (hi : i < n) :
    eraseLayer i (track n) = track (n-1) ∧ eraseLayer i (twins n) = twins (n-1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => cases n <;> simp [track, twins, eraseLayer, dropRoots, append]
    | succ i =>
      have h := ih i (by omega)
      cases n with
      | zero => omega
      | succ n =>
        simpa [track, twins, eraseLayer] using h.1

private theorem desc_after_split (l : List ℝ) (h : ∀ w ∈ l, 1 ≤ w) :
    descendants l = twins l.length := by
  cases l with
  | nil => rfl
  | cons v vs => simp [descendants, h v (by simp)]

private theorem forget_desc (a b : List ℝ) (v : ℝ) (hl : (a ++ v :: b).Pairwise (· < ·)) :
    eraseLayer a.length (descendants (a ++ v :: b)) = descendants (a ++ b) := by
  induction a with
  | nil =>
    by_cases h : 1 ≤ v
    · have hb := desc_after_split b (fun w hw => h.trans (List.pairwise_cons.mp hl |>.1 w hw).le)
      simpa [descendants, h, hb] using (erase_tracks 0 (b.length+1) (by omega)).2
    · simp [descendants, h, eraseLayer, dropRoots, append_empty]
  | cons w ws ih =>
    have hp := List.pairwise_cons.mp hl
    by_cases h : 1 ≤ w
    · have he := (erase_tracks (ws.length+1) ((ws ++ v :: b).length+1) (by simp)).2
      simpa [descendants, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he
    · simpa [descendants, h, eraseLayer] using congrArg (fun f => cons f nil) (ih hp.2)

private noncomputable def splitAtOne : History 2 :=
  ⟨fun l => cons (descendants l) nil, fun l _ => desc_shape l, fun a v b hl => by
    simpa [eraseLayer] using congrArg (fun f => cons f nil)
      (forget_desc a b v (List.pairwise_cons.mp hl.1).2)⟩

-- The positive-time call must use the descendant level of the actual history, not its root.
example : splitAtOne.lineages 0 = 1 ∧ splitAtOne.lineages (1/2) = 1 ∧
    splitAtOne.lineages 1 = 2 := by
  norm_num [History.lineages, splitAtOne, descendants, twins, track, width]

-- Joint observation: deleting the first positive cut removes exactly mass 7 (not 11 or 13)
-- and contracts that same genealogical layer while preserving both unequal root families.
private def markedMass : ℕ → ℝ≥0
  | 0 => 5
  | 1 => 7
  | 2 => 11
  | 3 => 13
  | _ => 0

example : (forgetObservation 0 (refined, markedMass)).1 = threeAndOne ∧
    (forgetObservation 0 (refined, markedMass)).2 0 = 5 ∧
    (forgetObservation 0 (refined, markedMass)).2 1 = 11 ∧
    (forgetObservation 0 (refined, markedMass)).2 2 = 13 ∧
    (forgetObservation 0 (refined, markedMass)).2 3 = 0 := by
  exact ⟨by decide, rfl, rfl, rfl, rfl⟩

-- This is a joint atom, not a product of two marginal probabilities. On the empty-forest
-- event the Poisson count is zero, so terminal mass is zero in that *same* Erlang draw.
public theorem critical_joint_extinction : fellerObservation 0 2 [] 0 1
    {a | a.1 = nil ∧ a.2 1 = 0} = ENNReal.ofReal (exp (-1)) := by
  let A : Set CutObservation := {a | a.1 = nil ∧ a.2 1 = 0}
  have hA : MeasurableSet A := (measurable_fst (measurableSet_singleton nil)).inter
    (((measurable_pi_apply 1).comp measurable_snd) (measurableSet_singleton 0))
  change fellerObservation 0 2 [] 0 1 A = _
  rw [fellerObservation, Measure.bind_apply hA Measurable.of_discrete.aemeasurable,
    lintegral_countable', tsum_eq_single 0]
  · simp [FellerBranchingDiffusion.erlang, Measure.dirac_apply' _ hA, A, tips,
      poissonMeasure_singleton,
      FellerBranchingDiffusion.clusterMean, FellerBranchingDiffusion.growth]
  · intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Measure.map_apply (by fun_prop) hA]
    have hpre : (fun (y : ℝ≥0) => (tips (n+1), fun i : ℕ =>
        if i = 0 then (1:ℝ≥0) else if i = 1 then y else 0)) ⁻¹' A = ∅ := by
      ext z; simp [A, tips]
    rw [hpre, measure_empty, zero_mul]

-- Dropping the *second* positive cut instead keeps mass 7 and skips mass 11.
example : forgetObservation 1 (refined, markedMass) =
    ((parent (tips 2)).append (parent (tips 1)), fun i =>
      match i with | 0 => 5 | 1 => 7 | 2 => 13 | _ => 0) := by
  apply Prod.ext
  · rfl
  · funext i
    rcases i with _ | (_ | (_ | i)) <;> rfl

-- Independent copies concatenate forests but add observations at *matching* indices.
-- In particular zero terminal mass does not force earlier mass contributions to vanish.
private theorem observationPower_pair (a : CutObservation) :
    observationPower (Measure.dirac a) 2 = Measure.dirac (a.1.append a.1, a.2 + a.2) := by
  simp only [observationPower, Measure.dirac_prod_dirac,
    Measure.map_dirac' (by fun_prop : Measurable
      (fun p : CutObservation × CutObservation => (p.1.1.append p.2.1, p.1.2 + p.2.2))),
    append_empty, add_zero]

example : (observationPower (Measure.dirac (tips 1, markedMass)) 2).map
    (fun a => (a.1, a.2 0, a.2 1, a.2 2, a.2 3, a.2 4)) =
    Measure.dirac (tips 2, 10, 14, 22, 26, 0) := by
  rw [observationPower_pair, Measure.map_dirac' (by fun_prop)]
  norm_num [markedMass, tips, append]

-- Without an intervening cut the *whole* mass vector, not just the terminal coordinate,
-- has law (x, Y, 0, ...), with Y drawn from the actual Feller transition kernel.
private theorem noCuts_massVector (α t u : ℝ) (x : ℝ≥0) (hu : u < t) :
    (fellerObservation α t [] u x).map Prod.snd =
      (FellerBranchingDiffusion.transitionKernel (1/2) α (t-u) x).map
        (fun y i => if i = 0 then x else if i = 1 then y else 0) := by
  simp only [fellerObservation, FellerBranchingDiffusion.transitionKernel, sub_pos.mpr hu,
    ↓reduceIte]
  rw [Measure.map_bind Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable,
    Measure.map_bind Measurable.of_discrete.aemeasurable (by fun_prop)]
  congr 1
  funext k
  rw [Measure.map_map measurable_snd (by fun_prop)]
  rfl

-- On a genuine single-intermediate-cut draw the forest and all three physical masses
-- are read together. The sum of the family contributions starts at v, not at zero:
-- the new mass at coordinate 0 is x, and the old coordinates 0,1 become 1,2.
private theorem oneCut_joint_coordinates (α t v : ℝ) (x : ℝ≥0) :
    (fellerObservation α t [v] 0 x).map (fun a => (a.1, a.2 0, a.2 1, a.2 2)) =
      let Y := FellerBranchingDiffusion.erlang 1 (FellerBranchingDiffusion.clusterRate (1/2) α v)
      let N := poissonMeasure (FellerBranchingDiffusion.clusterMean (1/2) α v * x).toNNReal
      let familyAtCut := Y.bind (fellerObservation α t [] v)
      let siblings := N.bind (observationPower (familyAtCut.map fun a => (parent a.1, a.2)))
      siblings.map (fun a => (a.1, x, a.2 0, a.2 1)) := by
  have hm : Measurable (fun a : CutObservation => (a.1, fun i =>
      Nat.casesOn (motive := fun _ => ℝ≥0) i x a.2)) := by
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro i
    cases i <;> dsimp <;> fun_prop
  rw [fellerObservation, Measure.map_map (by fun_prop) hm]
  simp only [sub_zero]
  rfl

end MathlibExtTest.Probability.FellerGenealogy
