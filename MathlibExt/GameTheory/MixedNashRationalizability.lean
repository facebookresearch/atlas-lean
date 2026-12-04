/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FiniteRationalizability
public import MathlibExt.GameTheory.MixedNashSupport
public import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Supports of mixed Nash equilibria are rationalizable

In a finite strategic game, let `σ` be a mixed Nash equilibrium: players randomize
independently. For player `i`, the opponents' independent strategies induce a *joint* belief on
opponent profiles, the product `τ ↦ ∏ j ≠ i, σ j (τ j)` (`productBelief`). The expected payoff of
a pure action against this belief is its payoff against the opponents' mixed strategies
(`pureExpectedPayoff_eq_beliefPayoff`), and the belief is supported on the opponents' supports.

By the support characterization of mixed Nash equilibria, every action in the support of `σ i` is
a best reply, among all of player `i`'s actions, to that belief. The supports therefore form a
self-justifying family, so every action played with positive probability is rationalizable. It
survives every round of never-best-reply elimination and every legal schedule of strict deletion
by mixtures, terminal or not, and each `σ i` stays supported on the survivors.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, Lemma 33.2,
  Definition 55.1 and Proposition 61.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity Finset MixedNashExistence FiniteRationalizability

namespace StrategicGame

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]

/-- The joint belief of player `i` induced by independent mixed strategies `σ`: the opponent
profile `τ` has probability `∏ j ≠ i, σ j (τ j)`. -/
noncomputable def productBelief (σ : ∀ j, StdSimplex ℝ (S j)) (i : ι) :
    StdSimplex ℝ (OpponentProfile S i) :=
  StdSimplex.ofWeights (fun τ ↦ ∏ j, (σ j.1).weights (τ j))
    (fun _ ↦ Finset.prod_nonneg fun j _ ↦ (σ j.1).weights_nonneg _)
    ((Fintype.prod_sum fun (j : {j // j ≠ i}) (x : S j.1) ↦ (σ j.1).weights x).symm.trans
      (Finset.prod_eq_one fun j _ ↦ (σ j.1).total_of_fintype))

theorem productBelief_weights (σ : ∀ j, StdSimplex ℝ (S j)) (i : ι)
    (τ : OpponentProfile S i) :
    (productBelief σ i).weights τ = ∏ j, (σ j.1).weights (τ j) :=
  StdSimplex.ofWeights_weights _ _ _ τ

/-- The product belief does not depend on player `i`'s own strategy. -/
theorem productBelief_update (σ : ∀ j, StdSimplex ℝ (S j)) (i : ι) (q : StdSimplex ℝ (S i)) :
    productBelief (Function.update σ i q) i = productBelief σ i := by
  ext τ
  rw [productBelief_weights, productBelief_weights]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne j.2]

/-- **Independent mixtures as a joint belief.** The expected payoff of the pure action `b` against
the opponents' independent mixed strategies equals its expected payoff against the induced joint
belief. -/
theorem pureExpectedPayoff_eq_beliefPayoff (G : StrategicGame ι S)
    (σ : ∀ j, StdSimplex ℝ (S j)) (i : ι) (b : S i) :
    pureExpectedPayoff G.payoff σ i b = G.beliefPayoff i (productBelief σ i) b := by
  have hsym : ∀ (x : S i) (τ : OpponentProfile S i),
      (Equiv.piSplitAt i S).symm (x, τ) = withAction τ x := by
    intro x τ
    rw [Equiv.symm_apply_eq]
    refine Prod.ext (by simp) (funext fun j ↦ ?_)
    simp [withAction_of_ne τ x j.2]
  have hprod : ∀ (x : S i) (τ : OpponentProfile S i),
      ∏ j, (Function.update σ i (StdSimplex.single b) j).weights (withAction τ x j) =
        (StdSimplex.single (R := ℝ) b).weights x * ∏ j, (σ j.1).weights (τ j) := by
    intro x τ
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp only [Function.update_self, withAction_self]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [Function.update_of_ne j.2, withAction_of_ne τ x j.2]
  unfold pureExpectedPayoff expectedPayoff
  rw [← (Equiv.piSplitAt i S).symm.sum_comp, Fintype.sum_prod_type]
  simp only [hsym, hprod]
  rw [Finset.sum_eq_single b]
  · unfold beliefPayoff
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [productBelief_weights]
    simp [StdSimplex.weights_single]
  · intro x _ hx
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    simp [StdSimplex.weights_single, Ne.symm hx]
  · simp

/-- The supports of a mixed profile, as a family of action sets. -/
def mixedSupport (σ : ∀ j, StdSimplex ℝ (S j)) : ∀ j, Set (S j) :=
  fun j ↦ {a | (σ j).weights a ≠ 0}

/-- The induced joint belief puts mass only on profiles of the opponents' supports. -/
theorem isBeliefWithin_productBelief (σ : ∀ j, StdSimplex ℝ (S j)) (i : ι) :
    IsBeliefWithin (productBelief σ i) (mixedSupport σ) := by
  intro τ hτ j
  rw [productBelief_weights] at hτ
  exact Finset.prod_ne_zero_iff.mp hτ j (Finset.mem_univ _)

/-- Every action in the support of a mixed Nash equilibrium is a best reply, among all of the
player's actions, to the joint belief induced by the opponents' equilibrium strategies. -/
theorem isBestReplyToBelief_productBelief_of_isMixedNash (G : StrategicGame ι S)
    {σ : ∀ j, StdSimplex ℝ (S j)} (h : IsMixedNash G.payoff σ) {i : ι} {a : S i}
    (ha : (σ i).weights a ≠ 0) :
    G.IsBestReplyToBelief i (productBelief σ i) Set.univ a := by
  intro b _
  rw [← pureExpectedPayoff_eq_beliefPayoff, ← pureExpectedPayoff_eq_beliefPayoff]
  exact (isMixedNash_iff_support G.payoff σ).mp h i a ha b

/-- **The supports of a mixed Nash equilibrium form a self-justifying family.** -/
theorem isSelfJustifying_mixedSupport_of_isMixedNash (G : StrategicGame ι S)
    {σ : ∀ j, StdSimplex ℝ (S j)} (h : IsMixedNash G.payoff σ) :
    G.IsSelfJustifying (mixedSupport σ) :=
  fun i _ ha ↦ ⟨productBelief σ i, isBeliefWithin_productBelief σ i,
    G.isBestReplyToBelief_productBelief_of_isMixedNash h ha⟩

/-- **Every action played in a mixed Nash equilibrium is rationalizable.** -/
theorem isRationalizable_of_isMixedNash (G : StrategicGame ι S) {σ : ∀ j, StdSimplex ℝ (S j)}
    (h : IsMixedNash G.payoff σ) {i : ι} {a : S i} (ha : (σ i).weights a ≠ 0) :
    G.IsRationalizable i a :=
  ⟨_, G.isSelfJustifying_mixedSupport_of_isMixedNash h, ha⟩

theorem mixedSupport_le_rationalizableSet_of_isMixedNash (G : StrategicGame ι S)
    {σ : ∀ j, StdSimplex ℝ (S j)} (h : IsMixedNash G.payoff σ) :
    mixedSupport σ ≤ G.rationalizableSet :=
  (G.isSelfJustifying_mixedSupport_of_isMixedNash h).le_rationalizableSet

/-- **Equilibrium supports survive every strict-deletion schedule.** Along any legal schedule of
strict deletion by mixtures from the whole game, terminal or not, no action played with positive
probability in a mixed Nash equilibrium is ever deleted. -/
theorem mem_of_reflTransGen_of_isMixedNash (G : StrategicGame ι S)
    {σ : ∀ j, StdSimplex ℝ (S j)} (h : IsMixedNash G.payoff σ) {X : ∀ j, Set (S j)}
    (hX : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X) {i : ι} {a : S i}
    (ha : (σ i).weights a ≠ 0) : a ∈ X i :=
  G.rationalizableSet_le_of_reflTransGen hX i (G.isRationalizable_of_isMixedNash h ha)

/-- Each equilibrium strategy stays a mixed strategy of every restricted game reached by a legal
schedule. -/
theorem isMixedSupportedIn_of_reflTransGen_of_isMixedNash (G : StrategicGame ι S)
    {σ : ∀ j, StdSimplex ℝ (S j)} (h : IsMixedNash G.payoff σ) {X : ∀ j, Set (S j)}
    (hX : Relation.ReflTransGen G.IsStrictDeletionStep ⊤ X) (i : ι) :
    IsMixedSupportedIn (σ i) (X i) :=
  fun _ ha ↦ G.mem_of_reflTransGen_of_isMixedNash h hX ha

/-- Equilibrium supports survive every round of never-best-reply elimination. -/
theorem mem_neverBestReplyIter_of_isMixedNash (G : StrategicGame ι S)
    {σ : ∀ j, StdSimplex ℝ (S j)} (h : IsMixedNash G.payoff σ) (n : ℕ) {i : ι} {a : S i}
    (ha : (σ i).weights a ≠ 0) : a ∈ G.neverBestReplyIter n i :=
  le_deletionIter _ (G.isSelfJustifying_mixedSupport_of_isMixedNash h) n i ha

end StrategicGame

end MathlibExt.GameTheory
