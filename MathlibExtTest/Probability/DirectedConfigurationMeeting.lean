/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DirectedConfiguration.Scale
import MathlibExt.Probability.DirectedConfiguration.Dynamics
public import MathlibExt.Probability.DirectedConfiguration.Limits

/-! # Finite checks distinguishing stub multiplicity, arrow direction and Kingman cutoffs -/

public section

open DirectedConfiguration MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

private def regular : Degrees 2 where
  outDeg _ := 2
  inDeg _ := 2
  out_pos _ := by decide
  balance := rfl

private def loops : regular.Matching := Equiv.refl _

private def mixed : regular.Matching := Equiv.swap ⟨0, (0 : Fin 2)⟩ ⟨1, (0 : Fin 2)⟩

-- Same degrees, different multigraphs. The loop matching has two parallel loops at zero;
-- swapping a single stub gives a loop and a cross edge rather than a simple graph.
example : regular.adjacency loops 0 0 = 2 ∧ regular.adjacency loops 0 1 = 0 := by decide
example : regular.adjacency mixed 0 0 = 1 ∧ regular.adjacency mixed 0 1 = 1 := by decide
example : regular.matchingLaw mixed = (24 : ℝ≥0∞)⁻¹ := by
  rw [Degrees.matchingLaw_apply]; rfl

-- The graph law is uniform on 24 matchings, not on their three distinct count matrices.
-- Of the six choices of which two heads receive row zero, only one gives two loops there.
example : regular.matchingLaw.toOuterMeasure {w | regular.adjacency w 0 0 = 2} =
    4 / (24 : ℝ≥0∞) := by
  classical
  rw [Degrees.matchingLaw, PMF.toOuterMeasure_uniformFintype_apply]
  congr 1

private def sink : Degrees 2 where
  outDeg _ := 2
  inDeg y := if y = 0 then 4 else 0
  out_pos _ := by decide
  balance := by decide

-- An allowed zero in-degree: all four stubs land at vertex zero, but both vertices can step.
example (w : sink.Matching) : sink.adjacency w 1 0 = 2 ∧ sink.adjacency w 1 1 = 0 := by
  have h := sink.sum_adjacency_in w 1
  have g := sink.sum_adjacency_out w 1
  simp only [Fin.sum_univ_two] at h g
  change sink.adjacency w 0 1 + sink.adjacency w 1 1 = 0 at h
  change sink.adjacency w 1 0 + sink.adjacency w 1 1 = 2 at g
  omega

example (w : sink.Matching) : sink.initialWalk w = PMF.pure 0 := by
  have hz (x : Fin 2) : sink.adjacency w x 1 = 0 := by
    have h := sink.sum_adjacency_in w 1
    simp only [Fin.sum_univ_two] at h
    change sink.adjacency w 0 1 + sink.adjacency w 1 1 = 0 at h
    rcases Nat.add_eq_zero_iff.mp h with ⟨h₀, h₁⟩
    fin_cases x <;> assumption
  have hj (x y : Fin 2) : sink.jump w x y = if y = 0 then 1 else 0 := by
    have h := sink.sum_adjacency_out w x
    simp only [Fin.sum_univ_two, hz, add_zero] at h
    fin_cases y <;> norm_num [Degrees.jump, h, hz, sink]
  apply sink.initialWalk_eq w
  · intro y; fin_cases y <;> norm_num [Fin.sum_univ_two, hj, PMF.pure_apply]
  · intro q hq
    have h1 := hq 1
    norm_num [hj, Fin.sum_univ_two] at h1
    have hzero : q 1 = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp h1.symm).resolve_right (q.apply_ne_top 1)
    have hsum := q.tsum_coe
    rw [tsum_fintype, Fin.sum_univ_two, hzero, add_zero] at hsum
    apply PMF.ext; intro i
    fin_cases i <;> simp [PMF.pure_apply, hzero, hsum]

example : regular.theta = √2 := by
  have h := (regular.theta_regular (k := 2) (by decide) (fun _ => rfl) (fun _ => rfl)).1
  norm_num at h; exact h

example : sink.theta = √2 / 3 := by
  have h := (sink.theta_out_regular (k := 2) (by decide) (fun _ => rfl)).1
  norm_num [Degrees.beta, Degrees.edges, sink, Fin.sum_univ_two] at h; exact h

-- Walkers at the tail move to the head; a voter at the tail instead copies the head's bit.
example : (move (0 : Fin 2) 1 0, move (0 : Fin 2) 1 1) = (1, 1) := by decide
private def colors (x : Fin 2) : Bool := decide (x = 1)
example : copyAlong colors 0 1 0 = true ∧ copyAlong colors 0 1 1 = true ∧
    copyAlong colors 1 0 0 = false ∧ copyAlong colors 1 0 1 = false := by decide +kernel

-- Independent initial positions include diagonal mass, rather than being conditioned apart.
example {μ : ProbabilityMeasure ℝ} (h : regular.MeetingLaw mixed ⟨1, one_pos⟩ μ) :
    cdf (μ : Measure ℝ) 0 = ∑ x, ((regular.initialWalk mixed x).toReal) ^ 2 := by
  rw [IsScaledAbsorptionLaw.at_zero h, Fintype.sum_prod_type]
  simp [sq]

-- With only loops a nonmonochromatic state never changes. No probability law on finite
-- real times can have the required CDF (one half at every nonnegative time).
private theorem loops_copy_rate : regular.arrowGenerator loops copyAlong = 0 := by
  ext s t
  have hs (x : Fin 2) : copyAlong s x x = s := Function.update_eq_self ..
  have ha (x y : Fin 2) : regular.adjacency loops x y = if x = y then 2 else 0 := by
    fin_cases x <;> fin_cases y <;> decide
  simp [Degrees.arrowGenerator, Degrees.jump, ha, Fin.sum_univ_two, hs]

example : ¬ ∃ μ, regular.ConsensusLaw loops ⟨1/2, by constructor <;> norm_num⟩ ⟨1, one_pos⟩ μ := by
  rintro ⟨μ, h⟩
  have c (t : ℝ) (ht : 0 ≤ t) : cdf (μ : Measure ℝ) t = cdf (μ : Measure ℝ) 0 := by
    rw [h t, h 0, loops_copy_rate]; simp [not_lt.mpr ht, ctmcTransition]
  have hz := IsScaledAbsorptionLaw.at_zero h
  have hu : cdf (μ : Measure ℝ) 0 = 1/2 := by
    rw [hz]
    norm_num [Fin.prod_univ_two, Fin.forall_fin_two]
    have en : (Finset.univ : Finset (Fin 2 → Bool)) =
        {fun _ => false, fun _ => true, colors, fun i => !(colors i)} := by decide +kernel
    rw [en, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
      Finset.sum_insert (by decide +kernel), Finset.sum_singleton]
    norm_num [colors]
  have hl : Tendsto (cdf (μ : Measure ℝ)) atTop (𝓝 (1/2 : ℝ)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.2
      ⟨0, fun t ht => (hu.symm.trans (c t ht).symm)⟩)
  have := tendsto_nhds_unique hl (tendsto_cdf_atTop (μ : Measure ℝ)); norm_num at this

-- On the realized all-loop matching the two walkers started at different sites never
-- coalesce. A positive normalization cannot turn this into a finite absorption time.
private theorem no_coalescence_law_loops (a : Set.Ioi (0 : ℝ)) :
    ¬ ∃ μ, regular.CoalescenceLaw loops a μ := by
  rintro ⟨μ, h⟩
  let update := fun (s : Fin 2 → Fin 2) (x y : Fin 2) i => move x y (s i)
  have ha (x y : Fin 2) : regular.adjacency loops x y = if x = y then 2 else 0 := by
    fin_cases x <;> fin_cases y <;> decide
  have hs (s : Fin 2 → Fin 2) (x : Fin 2) : update s x x = s := by
    funext i; by_cases hi : s i = x <;> simp [update, move, hi]
  have hQ : regular.arrowGenerator loops update = 0 := by
    ext s t; simp [Degrees.arrowGenerator, Degrees.jump, ha, Fin.sum_univ_two, hs]
  have hc (t : ℝ) (ht : 0 ≤ t) : cdf (μ : Measure ℝ) t = 0 := by
    have he := h t
    change cdf _ t = if t < 0 then 0 else ∑ s : Fin 2 → Fin 2, (if s = id then 1 else 0) *
      ∑ z, if decide (∀ i j, z i = z j) then ctmcTransition (regular.arrowGenerator loops update)
        (t * a.1) s z else 0 at he
    rw [he]
    suffices short : (∑ z : Fin 2 → Fin 2,
        if z 0 = z 1 ∧ z 1 = z 0 then (if id = z then (1 : ℝ) else 0) else 0) = 0 by
      simpa [not_lt.mpr ht, hQ, ctmcTransition, Fin.forall_fin_two, Matrix.one_apply] using short
    apply Finset.sum_eq_zero; intro z _
    by_cases h : id = z
    · subst z; norm_num
    · simp [h]
  have hl : Tendsto (cdf (μ : Measure ℝ)) atTop (𝓝 0) := tendsto_const_nhds.congr'
    (Filter.eventually_atTop.2 ⟨0, fun t ht => (hc t ht).symm⟩)
  have := tendsto_nhds_unique hl (tendsto_cdf_atTop (μ : Measure ℝ)); norm_num at this

-- In particular the old negative normalization has no representative in the common
-- scale domain of MeetingLaw, CoalescenceLaw and ConsensusLaw.
example : ¬ ∃ a : Set.Ioi (0 : ℝ), a.1 = -1 := by
  rintro ⟨a, ha⟩; have hp : 0 < a.1 := a.2; linarith

-- The actual probability measure at bias 1/3, not a hand-calculated surrogate.
-- Swapping the two geometric parameters would give 5/9 instead.
example : (cutoffLaw ⟨1/3, by constructor <;> norm_num⟩ : Measure ℕ).real {1} = 4/9 := by
  rw [cutoffLaw_one]; norm_num

-- K=1 includes the rate-one holding time (coordinate zero); K=2 excludes it.
theorem MathlibExtTest.strict_kingman_cutoffs :
    holdingTail 1 (fun i => if i = 0 then 1 else 0) = 1 ∧
    holdingTail 2 (fun i => if i = 0 then 1 else 0) = 0 := by
  constructor
  · simp [holdingTail]
  · have hz (i : ℕ) : (if 2 < i + 2 then (if i = 0 then (1 : ℝ) else 0) else 0) = 0 := by
      by_cases h : i = 0 <;> simp [h]
    simp only [holdingTail, hz, tsum_zero]

/-! ### Convergence in graph probability on a sequence of two-regular degree lists -/

private def regularSequence (k : ℕ) : Degrees (k + 1) where
  outDeg _ := 2
  inDeg _ := 2
  out_pos _ := by decide
  balance := rfl

-- A property satisfied by every matching has exceptional mass zero.
private theorem typical_all {P : (k : ℕ) → (regularSequence k).Matching → Prop}
    (h : ∀ k w, P k w) : Typical regularSequence P := by
  simp [Typical, h]

-- Conversely, if no matching qualifies, the exceptional mass is identically one, not zero.
private theorem not_typical_none {P : (k : ℕ) → (regularSequence k).Matching → Prop}
    (h : ∀ k w, ¬ P k w) : ¬ Typical regularSequence P := by
  intro ht
  have whole (k : ℕ) : (regularSequence k).matchingLaw.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)
  simp [Typical, h, whole] at ht

example : Typical regularSequence (fun _ _ => True) := typical_all fun _ _ => trivial

example : ¬ Typical regularSequence (fun _ _ => False) := not_typical_none fun _ _ => id

-- Typical does not require every matching to qualify: the identity matching exists at
-- every size, but its mass is exactly 1/(2(k+1))!, which tends to zero.
private def identityMatching (k : ℕ) : (regularSequence k).Matching := Equiv.refl _

private theorem typical_not_identity :
    Typical regularSequence (fun k w => w ≠ identityMatching k) := by
  unfold Typical
  have mass (k : ℕ) : (regularSequence k).matchingLaw.toOuterMeasure
      {w | ¬ w ≠ identityMatching k} = (((k + 1) * 2).factorial : ℝ≥0∞)⁻¹ := by
    have he : {w | ¬ w ≠ identityMatching k} = {identityMatching k} := by ext; simp
    rw [he, PMF.toOuterMeasure_apply_singleton, Degrees.matchingLaw_apply]
    simp [regularSequence]
  simp only [mass]
  have hfac : Tendsto (fun k : ℕ => ((k + 1) * 2).factorial) atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (by omega : k ≤ (k + 1) * 2) (Nat.self_le_factorial _))
      tendsto_id
  exact ENNReal.tendsto_inv_nat_nhds_zero.comp hfac

-- Fix the same law on every matching. Its distance to the target vanishes for every tolerance.
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein in
example (target : ProbabilityMeasure ℝ) :
    QuenchedLimit regularSequence (fun _ _ μ => μ = target) target := by
  intro ε hε
  apply typical_all; intro k w
  exact ⟨target, rfl, by simpa only [wasserstein_self one_pos] using ENNReal.coe_pos.mpr hε⟩

-- If a fixed target law is absent only on that one matching at each size, the absence
-- counts as an exception but does not prevent convergence.
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein in
example (target : ProbabilityMeasure ℝ) : QuenchedLimit regularSequence
    (fun k w μ => w ≠ identityMatching k ∧ μ = target) target := by
  intro ε hε
  have good (k : ℕ) (w : (regularSequence k).Matching) :
      (∃ μ : ProbabilityMeasure ℝ, (w ≠ identityMatching k ∧ μ = target) ∧
        wasserstein 1 μ target < (ε : ℝ≥0∞)) ↔ w ≠ identityMatching k := by
    refine ⟨fun ⟨_, h, _⟩ => h.1, fun hw => ⟨target, ⟨hw, rfl⟩, ?_⟩⟩
    simpa only [wasserstein_self one_pos] using ENNReal.coe_pos.mpr hε
  simpa only [Typical, good] using typical_not_identity

-- A law may exist but be wrong: the two point masses are a unit apart even before the limit.
private noncomputable def pointMass (x : ℝ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac x, inferInstance⟩

open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein in
example : ¬ QuenchedLimit regularSequence (fun _ _ μ => μ = pointMass 0) (pointMass 1) := by
  intro h
  apply not_typical_none _ (h 1 one_pos)
  intro k w ⟨μ, hμ, hclose⟩
  change μ = pointMass 0 at hμ
  rw [hμ] at hclose
  norm_num [pointMass, wasserstein_dirac one_pos, edist_dist, Real.dist_eq] at hclose

-- Repeat the already-tested two-vertex all-loop absorption predicate as a *fixed* law
-- specification on every matching. This tests how missing witnesses are counted; it does
-- not assert that all graphs of a two-regular degree sequence are disconnected.
example (target : ProbabilityMeasure ℝ) : ¬ QuenchedLimit regularSequence
    (fun _ _ μ => regular.CoalescenceLaw loops ⟨1, one_pos⟩ μ) target := by
  intro h
  apply not_typical_none _ (h 1 one_pos)
  intro k w ⟨μ, hμ, _⟩
  exact no_coalescence_law_loops ⟨1, one_pos⟩ ⟨μ, hμ⟩
