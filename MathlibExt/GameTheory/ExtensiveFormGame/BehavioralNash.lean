/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.Kuhn
import MathlibExt.Analysis.Convex.StdSimplexWeights
import MathlibExt.GameTheory.MixedPayoffProductMeasure
import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# Nash equilibrium in behavioral strategies

**Perfect recall and equilibrium.** To realize a mixed equilibrium in behavioral strategies,
we must preserve payoffs not just at the proposed profile $\beta$, but also when any one player
replaces their whole behavioral strategy. The bridge proved here factors each leaf probability
into a chance factor and one personal-trace probability per player. It applies to arbitrary
opponents' mixtures, without successively treating the opponents as pure.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.2, Theorem 6.2.8 and Corollary 6.2.9, pp. 121–122. The
theorem realizes an individual mixed strategy in a perfect-recall game, and the corollary states
existence of a behavioral Nash equilibrium. The simultaneous leaf-law comparison for a profile and
unilateral deviations and the trace factorization are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ExtensiveFormGame

open Finset Convexity
open scoped ENNReal

variable {ι : Type*} {I : ι → Type*} {A : ∀ i, I i → Type*} [DecidableEq ι]

/-- **Behavioral Nash equilibrium.** At the profile $\beta$, no player raises their expected
terminal payoff by unilaterally replacing the distributions at any or all of their information
sets, with every other player's behavioral strategy unchanged.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.2, Corollary 6.2.9, p. 122, states existence in a finite
extensive game of perfect recall. The expected-payoff predicate comparing arbitrary unilateral
changes of behavioral policy is the formulation used here. -/
def IsBehavioralNash [∀ i h, Fintype (A i h)] (t : ExtensiveFormGame ι I A)
    (β : ∀ i, BehaviorStrategy A i) : Prop :=
  ∀ i (δ : BehaviorStrategy A i),
    t.expectedPayoff (t.behaviorDistribution (Function.update β i δ)) i ≤
      t.expectedPayoff (t.behaviorDistribution β) i

section FiniteProfiles

variable [Fintype ι]

-- For a fixed leaf, only the own-reach factors depend on the profile; c comes from chance.
private theorem exists_chance_factor : ∀ (t : ExtensiveFormGame ι I A) (l : t.Leaf),
    ∃ c : ℝ≥0∞, ∀ β : ∀ i, BehaviorStrategy A i,
      t.reach β l = c * ∏ i, ownReach (β i) (t.trace i l)
  | .terminal _, _ => ⟨1, fun β => by simp [reach, trace]⟩
  | .chance law next, ⟨a, l⟩ => by
    obtain ⟨c, hc⟩ := exists_chance_factor (next a) l
    exact ⟨law a * c, fun β => by simp [reach, hc, mul_assoc]⟩
  | .decision j h next, ⟨a, l⟩ => by
    obtain ⟨c, hc⟩ := exists_chance_factor (next a) l
    refine ⟨c, fun β => ?_⟩
    have hstep : (∏ i, ownReach (β i) (ownMove i j h a)) = β j h a := by
      rw [Fintype.prod_eq_single j fun i hij => by simp [ownMove_of_ne hij.symm]]
      simp
    simp only [reach, hc, trace_decision, ownReach_append, prod_mul_distrib, hstep]
    ac_rfl

variable [∀ i, Fintype (I i)] [∀ i h, Fintype (A i h)]

-- Average the pure-plan factorization over the independent complete plans. Distributivity
-- turns the sum over profiles into one sum of consistent-plan weights per player.
private theorem mixedDistribution_eq_of_trace (t : ExtensiveFormGame ι I A)
    (μ : ∀ i, MixedStrategy A i) (β : ∀ i, BehaviorStrategy A i)
    (hm : ∀ i l, seqMass (μ i) (t.trace i l) = ownReach (β i) (t.trace i l)) :
    t.mixedDistribution μ = t.behaviorDistribution β := by
  classical
  ext l
  obtain ⟨c, hc⟩ := exists_chance_factor t l
  have hp (s : ∀ i, PureStrategy A i) : t.pureDistribution s l =
      c * ∏ i, ownReach (fun h => PMF.pure (s i h)) (t.trace i l) := by
    rw [pureDistribution_eq, behaviorDistribution_apply, hc]
    rfl
  have hm' (i : ι) : (∑ s : PureStrategy A i,
      μ i s * ownReach (fun h => PMF.pure (s h)) (t.trace i l)) = seqMass (μ i) (t.trace i l) := by
    rw [seqMass_eq_tsum, tsum_fintype]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : Consistent s (t.trace i l) <;> simp [ownReach_pure, hs]
  have hw (s : ∀ i, PureStrategy A i) : mixedProfileDistribution μ s = ∏ i, μ i (s i) := rfl
  rw [mixedDistribution, PMF.bind_apply, tsum_fintype, behaviorDistribution_apply, hc]
  simp_rw [← hm, ← hm', Fintype.prod_sum, mul_sum, prod_mul_distrib, hw, hp]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

/-- **Realizing a profile and its deviations.** In a finite extensive game with nonempty
action sets and perfect recall for every player, every mixed profile $\mu$ has a behavioral
profile $\beta$ with the same terminal-history law. For every player and every behavioral deviation
$\delta$, the laws still agree: replace the player's mixture by independent plan draws from
$\delta$ and their behavior by $\delta$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §6.2, Definition 6.2.6 and Theorem 6.2.8, pp. 121–122, use
reach probabilities at nodes and realization of an individual strategy; Corollary 6.2.9 states
equilibrium existence. The simultaneous terminal-law comparison for the whole profile and all
unilateral behavioral deviations is proved here. -/
theorem exists_behaviorProfile_realizing_deviations [∀ i h, Nonempty (A i h)]
    (t : ExtensiveFormGame ι I A) (hr : ∀ i, t.PerfectRecall i) (μ : ∀ i, MixedStrategy A i) :
    ∃ β : ∀ i, BehaviorStrategy A i, t.mixedDistribution μ = t.behaviorDistribution β ∧
      ∀ i (δ : BehaviorStrategy A i),
        t.mixedDistribution (Function.update μ i (behaviorToMixed δ)) =
          t.behaviorDistribution (Function.update β i δ) := by
  let β := fun i => t.mixedToBehavior i (μ i) (fun _ => PMF.pure (Classical.arbitrary _))
  have hm (i : ι) (l : t.Leaf) : seqMass (μ i) (t.trace i l) = ownReach (β i) (t.trace i l) :=
    (ownReach_mixedToBehavior t _ _ fun _ _ _ _ he => (hr i).ownPrefix_eq he).symm
  refine ⟨β, mixedDistribution_eq_of_trace t μ β hm, fun i δ => ?_⟩
  apply mixedDistribution_eq_of_trace
  intro j l
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using seqMass_behaviorToMixed δ ((hr i).nodup_trace l)
  · simpa only [Function.update_of_ne h] using hm j l

open Classical in
private theorem expectedPayoff_mixed [∀ i h, Nonempty (A i h)] (t : ExtensiveFormGame ι I A)
    (σ : ∀ i, StdSimplex ℝ (PureStrategy A i)) (i : ι) :
    t.expectedPayoff (t.mixedDistribution (fun j => (σ j).toPMF)) i =
      MixedNashExistence.expectedPayoff t.toStrategicGame.payoff σ i := by
  classical
  have hw (s : ∀ i, PureStrategy A i) : (mixedProfileDistribution (fun j => (σ j).toPMF) s).toReal =
      ∏ j, (σ j).weights (s j) := by
    change (∏ j, (σ j).toPMF (s j)).toReal = _
    simp only [ENNReal.toReal_prod, StdSimplex.toPMF_apply,
      ENNReal.toReal_ofReal ((σ _).weights_nonneg _)]
  simp only [expectedPayoff, mixedDistribution, PMF.toReal_bind_apply_of_fintype, hw,
    MixedNashExistence.expectedPayoff, toStrategicGame, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

private theorem exists_simplex_toPMF {X : Type*} [Fintype X] (p : PMF X) :
    ∃ q : StdSimplex ℝ X, q.toPMF = p := by
  have hsum : ∑ x, (p x).toReal = 1 := by
    have h : ∑ x, p x = 1 := (tsum_fintype _).symm.trans p.tsum_coe
    rw [← ENNReal.toReal_sum fun x _ => p.apply_ne_top x, h, ENNReal.toReal_one]
  refine ⟨StdSimplex.ofWeights (fun x => (p x).toReal) (fun _ => ENNReal.toReal_nonneg) hsum, ?_⟩
  ext x
  simp [p.apply_ne_top]

end FiniteProfiles

/-- **Existence of a behavioral Nash equilibrium.** Every finite extensive-form game with
nonempty action sets and perfect recall for every player admits a behavioral profile $\beta$ from
which no player gains by any unilateral behavioral deviation.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.2, Corollary 6.2.9, p. 122. -/
theorem exists_isBehavioralNash [Finite ι] [∀ i, Finite (I i)] [∀ i h, Fintype (A i h)]
    [∀ i h, Nonempty (A i h)] (t : ExtensiveFormGame ι I A)
    (hr : ∀ i, t.PerfectRecall i) : ∃ β, t.IsBehavioralNash β := by
  classical
  let := Fintype.ofFinite ι
  let (i : ι) := Fintype.ofFinite (I i)
  obtain ⟨σ, hσ⟩ := MixedNashExistence.exists_isMixedNash t.toStrategicGame.payoff
  obtain ⟨β, hβ, hdev⟩ := exists_behaviorProfile_realizing_deviations t hr (fun j => (σ j).toPMF)
  refine ⟨β, fun i δ => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_simplex_toPMF (behaviorToMixed δ)
  have hup : (fun j => ((Function.update σ i τ) j).toPMF) =
      Function.update (fun j => (σ j).toPMF) i (behaviorToMixed δ) := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hτ
    · simp only [Function.update_of_ne hj]
  have hn := hσ i τ
  rwa [← expectedPayoff_mixed, ← expectedPayoff_mixed, hup, hdev, hβ] at hn

end MathlibExt.GameTheory.ExtensiveFormGame
