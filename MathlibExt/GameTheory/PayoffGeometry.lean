/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.GameTheory.MixedNashSupport
public import MathlibExt.GameTheory.MixedPayoffComputations
public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Order.Lattice

/-!
# Feasible and individually rational payoffs of a finite stage game

Fix a finite `StrategicGame` `G` (finitely many players, each with a finite nonempty action
set). This file sets out the payoff geometry used by repeated-game arguments.

## Conventions and main results

* **Feasible payoffs.** `feasiblePayoffs G` is the convex hull, with real weights, of the
  pure-profile payoff vectors. `mem_feasiblePayoffs_iff` shows that it is exactly the set of
  payoff vectors of *correlated lotteries* `μ : StdSimplex ℝ (∀ i, A i)` over pure profiles.
  Independent mixing is the special case of the product lottery `productLottery σ`, whose
  payoff is the Atlas expected payoff `MixedNashExistence.expectedPayoff`
  (`lotteryPayoff_productLottery`), so every independent mixed payoff vector is feasible. The
  converse fails in general: the test module exhibits a feasible vector that no independent
  profile attains.
* **Minmax convention.** `minmaxPayoff G i` is the *mixed* minmax payoff: the other players
  choose independent mixed strategies (a product, not a correlated punishment), player `i`
  then best-responds, and the opponents minimise that best-response value. Player `i`'s own
  entry of the profile is ignored (`bestResponseValue_update`). The infimum is attained
  (`exists_minmaxProfile`), and against every profile of the others player `i` has a pure action
  securing it (`exists_minmaxPayoff_le_pureExpectedPayoff`, quantified `∀ σ, ∃ a`).
  `pureMinmaxPayoff` is the pure-opponent variant, which can only be larger
  (`minmaxPayoff_le_pureMinmaxPayoff`), and `maxminPayoff` is the security level that player `i`
  can guarantee by committing to a mixed strategy first, which can only be smaller
  (`maxminPayoff_le_minmaxPayoff`).
* **Nash payoffs are individually rational.** Every mixed Nash equilibrium gives each player at
  least the minmax payoff (`minmaxPayoff_le_of_isMixedNash`), and likewise for pure Nash
  equilibria (`minmaxPayoff_le_payoff_of_isNash`). Weak and strict individual rationality
  (`IsIndividuallyRational`, `IsStrictlyIndividuallyRational`) are stated separately from strict
  Pareto domination of a given Nash payoff; the latter implies the former
  (`isStrictlyIndividuallyRational_of_isMixedNash_of_lt`). Nothing here says that a profile
  attaining a minmax payoff is a Nash equilibrium.
* **Two players.** `MixedNashExistence.expectedPayoff_fin_two` rewrites a two-player expected
  payoff as the bimatrix payoff `LemkeHowsonWanted.bilinPayoff`.

## References

* D. Fudenberg and E. Maskin, *The folk theorem in repeated games with discounting or with
  incomplete information*, Econometrica 54 (1986), 533–554, §2: p. 536 defines player `j`'s
  minimax value `v_j*` as the minimum, over mixed strategies of the other players chosen
  independently, of `j`'s best-response payoff, and notes that in any equilibrium `j`'s expected
  payoff is at least `v_j*`; its footnote 8 notes that with three or more players a correlated
  punishment can hold `j` lower, so max-min and min-max can differ, and rules correlated
  punishments out. p. 537 takes the feasible set to be the convex hull of the pure payoff vectors
  (players may use a public randomizing device) and calls the feasible payoffs that strictly
  exceed the minimax point in every coordinate individually rational.
* R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press (1992), §2.3.B
  (feasible payoffs as convex combinations of the pure-strategy payoff vectors with real
  weights, and the Nash payoff `e` that Friedman's theorem requires to be strictly exceeded).
* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press (1994), for contrast:
  §8.3 takes feasible payoff profiles with rational weights, and §8.5 defines the minmax payoff
  with deterministic punishments (`pureMinmaxPayoff` here), noting that letting the punishers
  mix, independently or with correlation, changes the set of enforceable payoff profiles. The
  real weights and the minmax against independently mixing opponents used here follow Fudenberg
  and Maskin and Gibbons, not Osborne and Rubinstein.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace StrategicGame

open Convexity Finset
open MixedNashExistence (expectedPayoff IsMixedNash pureExpectedPayoff
  expectedPayoff_update_eq_sum pureExpectedPayoff_update expectedPayoff_single
  isMixedNash_iff_forall_pureExpectedPayoff_le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-! ### Feasible payoffs and lotteries -/

/-- The payoff vector `(u_j(a))_j` of the pure profile `a`. -/
def payoffVector (G : StrategicGame ι A) (a : ∀ i, A i) : ι → ℝ :=
  fun j => G.payoff j a

/-- The payoff vector of a correlated lottery `μ` over pure profiles:
`x_j = ∑ₐ μ(a) u_j(a)`. -/
def lotteryPayoff (G : StrategicGame ι A) (μ : StdSimplex ℝ (∀ i, A i)) : ι → ℝ :=
  fun j => ∑ a, μ.weights a * G.payoff j a

/-- The feasible payoffs: the convex hull of the pure-profile payoff vectors. -/
def feasiblePayoffs (G : StrategicGame ι A) : Set (ι → ℝ) :=
  convexHull ℝ (Set.range G.payoffVector)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- The feasible set is convex. -/
theorem convex_feasiblePayoffs (G : StrategicGame ι A) : Convex ℝ G.feasiblePayoffs :=
  convex_convexHull ℝ _

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- The payoff vector of a pure profile is feasible. -/
theorem payoffVector_mem_feasiblePayoffs (G : StrategicGame ι A) (a : ∀ i, A i) :
    G.payoffVector a ∈ G.feasiblePayoffs :=
  subset_convexHull ℝ _ ⟨a, rfl⟩

/-- The point-mass lottery at `a` pays the payoff vector of `a`. -/
theorem lotteryPayoff_single (G : StrategicGame ι A) (a : ∀ i, A i) :
    G.lotteryPayoff (StdSimplex.single a) = G.payoffVector a := by
  classical
  funext j
  simp only [lotteryPayoff, payoffVector, StdSimplex.weights_single]
  rw [sum_eq_single a (fun b _ hb => by simp [Finsupp.single_eq_of_ne hb])
    (fun h => absurd (mem_univ a) h)]
  simp

/-- **Feasible payoffs are lottery payoffs.** A vector is in the convex hull of the
pure-profile payoff vectors exactly when it is the payoff vector of some correlated lottery
over pure profiles. -/
theorem mem_feasiblePayoffs_iff (G : StrategicGame ι A) (x : ι → ℝ) :
    x ∈ G.feasiblePayoffs ↔ ∃ μ : StdSimplex ℝ (∀ i, A i), G.lotteryPayoff μ = x := by
  classical
  unfold feasiblePayoffs
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    let f : (∀ i, A i) → ℝ := fun a => if a ∈ s then w a else 0
    have hf0 : ∀ a, 0 ≤ f a := fun a => by
      by_cases ha : a ∈ s
      · simp [f, ha, hw0 a ha]
      · simp [f, ha]
    have hf1 : ∑ a, f a = 1 := by
      simp only [f]
      rw [sum_ite_mem, univ_inter, hw1]
    refine ⟨⟨Finsupp.equivFunOnFinite.symm f, fun a => by simpa using hf0 a,
      by simpa [Finsupp.sum_fintype] using hf1⟩, ?_⟩
    rw [s.affineCombination_eq_linear_combination _ _ hw1]
    funext j
    simp only [lotteryPayoff, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, payoffVector, f, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  · rintro ⟨μ, rfl⟩
    refine ⟨univ, fun a => μ.weights a, fun a _ => μ.weights_nonneg a, μ.total_of_fintype, ?_⟩
    rw [univ.affineCombination_eq_linear_combination _ _ μ.total_of_fintype]
    funext j
    simp [lotteryPayoff, payoffVector, Finset.sum_apply]

/-- The lottery `a ↦ ∏ⱼ σⱼ(aⱼ)` of independent mixing according to the mixed profile `σ`, built
from `CorrelatedEquilibrium.productDist`. -/
noncomputable def productLottery (σ : ∀ i, StdSimplex ℝ (A i)) : StdSimplex ℝ (∀ i, A i) where
  weights := Finsupp.equivFunOnFinite.symm
    (CorrelatedEquilibrium.productDist fun j => ⇑(σ j).weights)
  nonneg a := by
    simpa using (CorrelatedEquilibrium.isDistribution_productDist
      (fun j b => (σ j).weights_nonneg b) (fun j => (σ j).total_of_fintype)).1 a
  total := by
    simpa [Finsupp.sum_fintype] using (CorrelatedEquilibrium.isDistribution_productDist
      (fun j b => (σ j).weights_nonneg b) (fun j => (σ j).total_of_fintype)).2

/-- The product lottery gives each pure profile the product of its marginal probabilities. -/
theorem productLottery_weights (σ : ∀ i, StdSimplex ℝ (A i)) (a : ∀ i, A i) :
    (productLottery σ).weights a = ∏ j, (σ j).weights (a j) :=
  rfl

/-- **Independent play is a lottery.** The payoff vector of the product lottery of `σ` is the
vector of expected payoffs `MixedNashExistence.expectedPayoff` under independent mixing. -/
theorem lotteryPayoff_productLottery (G : StrategicGame ι A) (σ : ∀ i, StdSimplex ℝ (A i)) :
    G.lotteryPayoff (productLottery σ) = fun i => expectedPayoff G.payoff σ i :=
  rfl

/-- Every vector of expected payoffs of an independent mixed profile is feasible. -/
theorem expectedPayoff_mem_feasiblePayoffs (G : StrategicGame ι A)
    (σ : ∀ i, StdSimplex ℝ (A i)) :
    (fun i => expectedPayoff G.payoff σ i) ∈ G.feasiblePayoffs :=
  (G.mem_feasiblePayoffs_iff _).2 ⟨productLottery σ, rfl⟩

/-! ### Bounds on expected payoffs -/

/-- The product weights of a mixed profile sum to one. -/
theorem sum_prod_weights (σ : ∀ i, StdSimplex ℝ (A i)) :
    ∑ a : (∀ i, A i), ∏ j, (σ j).weights (a j) = 1 :=
  (CorrelatedEquilibrium.isDistribution_productDist
    (fun j b => (σ j).weights_nonneg b) (fun j => (σ j).total_of_fintype)).2

/-- If every pure profile in the support of the mixed profile `σ` pays player `i` at least `c`,
so does `σ`. -/
theorem le_expectedPayoff_of_forall (u : ι → (∀ i, A i) → ℝ) (σ : ∀ i, StdSimplex ℝ (A i))
    (i : ι) (c : ℝ) (h : ∀ a : ∀ j, A j, (∀ j, (σ j).weights (a j) ≠ 0) → c ≤ u i a) :
    c ≤ expectedPayoff u σ i := by
  unfold expectedPayoff
  calc c = ∑ a : (∀ j, A j), (∏ j, (σ j).weights (a j)) * c := by
        rw [← sum_mul, sum_prod_weights, one_mul]
    _ ≤ ∑ a : (∀ j, A j), (∏ j, (σ j).weights (a j)) * u i a := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : ∀ j, (σ j).weights (a j) ≠ 0
        · exact mul_le_mul_of_nonneg_left (h a ha)
            (prod_nonneg fun j _ => (σ j).weights_nonneg _)
        · simp only [not_forall, not_not] at ha
          obtain ⟨j, hj⟩ := ha
          rw [prod_eq_zero (mem_univ j) hj, zero_mul, zero_mul]

/-- If every pure profile in the support of the mixed profile `σ` pays player `i` at most `c`,
so does `σ`. -/
theorem expectedPayoff_le_of_forall (u : ι → (∀ i, A i) → ℝ) (σ : ∀ i, StdSimplex ℝ (A i))
    (i : ι) (c : ℝ) (h : ∀ a : ∀ j, A j, (∀ j, (σ j).weights (a j) ≠ 0) → u i a ≤ c) :
    expectedPayoff u σ i ≤ c := by
  have := le_expectedPayoff_of_forall (fun j a => -u j a) σ i (-c)
    (fun a ha => neg_le_neg (h a ha))
  rw [MixedNashExistence.expectedPayoff_neg] at this
  linarith

/-- Expected payoffs are continuous in the mixed profile. -/
theorem continuous_expectedPayoff (u : ι → (∀ i, A i) → ℝ) (i : ι) :
    Continuous fun σ : (∀ j, StdSimplex ℝ (A j)) => expectedPayoff u σ i := by
  unfold expectedPayoff
  refine continuous_finsetSum _ fun a _ => ?_
  refine Continuous.mul (continuous_finsetProd _ fun j _ => ?_) continuous_const
  exact (StdSimplex.continuous_weights_apply ℝ (a j)).comp (continuous_apply j)

/-! ### Best responses and the minmax payoff -/

/-- **Best-response value.** The largest expected payoff player `i` can obtain against the
independent mixed strategies of the other players in `σ`; the entry `σ i` is ignored. It is
attained by a pure action, and no mixed strategy does better
(`expectedPayoff_update_le_bestResponseValue`). -/
noncomputable def bestResponseValue (G : StrategicGame ι A) (i : ι)
    (σ : ∀ j, StdSimplex ℝ (A j)) : ℝ :=
  (univ : Finset (A i)).sup' (univ_nonempty_iff.2 (G.strategy_nonempty i))
    fun a => pureExpectedPayoff G.payoff σ i a

/-- Each pure action earns at most the best-response value. -/
theorem pureExpectedPayoff_le_bestResponseValue (G : StrategicGame ι A) (i : ι)
    (σ : ∀ j, StdSimplex ℝ (A j)) (a : A i) :
    pureExpectedPayoff G.payoff σ i a ≤ G.bestResponseValue i σ :=
  le_sup' (fun b => pureExpectedPayoff G.payoff σ i b) (mem_univ a)

/-- **Pure best responses exist.** For every mixed profile `σ`, some pure action of player `i`
(depending on `σ`) attains the best-response value against `σ₋ᵢ`. -/
theorem exists_pureExpectedPayoff_eq_bestResponseValue (G : StrategicGame ι A) (i : ι) :
    ∀ σ : ∀ j, StdSimplex ℝ (A j),
      ∃ a : A i, pureExpectedPayoff G.payoff σ i a = G.bestResponseValue i σ := by
  intro σ
  obtain ⟨a, -, ha⟩ := exists_mem_eq_sup' (univ_nonempty_iff.2 (G.strategy_nonempty i))
    fun b => pureExpectedPayoff G.payoff σ i b
  exact ⟨a, ha.symm⟩

/-- No mixed strategy of player `i` earns more than the best-response value. -/
theorem expectedPayoff_update_le_bestResponseValue (G : StrategicGame ι A) (i : ι)
    (σ : ∀ j, StdSimplex ℝ (A j)) (τ : StdSimplex ℝ (A i)) :
    expectedPayoff G.payoff (Function.update σ i τ) i ≤ G.bestResponseValue i σ := by
  rw [expectedPayoff_update_eq_sum]
  calc ∑ a, τ.weights a * pureExpectedPayoff G.payoff σ i a
      ≤ ∑ a, τ.weights a * G.bestResponseValue i σ :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (G.pureExpectedPayoff_le_bestResponseValue i σ a) (τ.weights_nonneg a)
    _ = G.bestResponseValue i σ := by rw [← sum_mul, τ.total_of_fintype, one_mul]

/-- In particular, the expected payoff of `σ` itself is at most the best-response value. -/
theorem expectedPayoff_le_bestResponseValue (G : StrategicGame ι A) (i : ι)
    (σ : ∀ j, StdSimplex ℝ (A j)) :
    expectedPayoff G.payoff σ i ≤ G.bestResponseValue i σ := by
  simpa using G.expectedPayoff_update_le_bestResponseValue i σ (σ i)

/-- The best-response value of player `i` does not depend on player `i`'s own entry. -/
theorem bestResponseValue_update (G : StrategicGame ι A) (i : ι)
    (σ : ∀ j, StdSimplex ℝ (A j)) (τ : StdSimplex ℝ (A i)) :
    G.bestResponseValue i (Function.update σ i τ) = G.bestResponseValue i σ := by
  unfold bestResponseValue
  congr 1
  funext a
  exact pureExpectedPayoff_update G.payoff σ i τ a

/-- A mixed profile is a Nash equilibrium exactly when every player's expected payoff reaches
the player's best-response value. -/
theorem isMixedNash_iff_bestResponseValue_le (G : StrategicGame ι A)
    (σ : ∀ j, StdSimplex ℝ (A j)) :
    IsMixedNash G.payoff σ ↔ ∀ i, G.bestResponseValue i σ ≤ expectedPayoff G.payoff σ i := by
  rw [isMixedNash_iff_forall_pureExpectedPayoff_le]
  exact forall_congr' fun i => ⟨fun h => sup'_le _ _ fun a _ => h a,
    fun h a => (G.pureExpectedPayoff_le_bestResponseValue i σ a).trans h⟩

/-- At a profile of point masses, the payoff of a pure deviation is a table entry. -/
theorem pureExpectedPayoff_single (G : StrategicGame ι A) (a : ∀ j, A j) (i : ι) (b : A i) :
    pureExpectedPayoff G.payoff (fun j => StdSimplex.single (a j)) i b =
      G.payoff i (Function.update a i b) := by
  unfold pureExpectedPayoff
  have : Function.update (fun j => StdSimplex.single (a j)) i (StdSimplex.single b) =
      fun j => (StdSimplex.single (Function.update a i b j) : StdSimplex ℝ (A j)) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  rw [this, expectedPayoff_single]

/-- At a profile of point masses, the best-response value is the best pure deviation payoff. -/
theorem bestResponseValue_single (G : StrategicGame ι A) (a : ∀ j, A j) (i : ι) :
    G.bestResponseValue i (fun j => StdSimplex.single (a j)) =
      (univ : Finset (A i)).sup' (univ_nonempty_iff.2 (G.strategy_nonempty i))
        fun b => G.payoff i (Function.update a i b) := by
  simp only [bestResponseValue, pureExpectedPayoff_single]

/-- Best-response values are bounded below by the smallest payoff of player `i`. -/
theorem inf'_payoff_le_bestResponseValue (G : StrategicGame ι A) (i : ι)
    (σ : ∀ j, StdSimplex ℝ (A j)) :
    (univ : Finset (∀ j, A j)).inf'
        (univ_nonempty_iff.2 (@Pi.instNonempty _ _ G.strategy_nonempty)) (G.payoff i) ≤
      G.bestResponseValue i σ := by
  obtain ⟨a⟩ := G.strategy_nonempty i
  refine le_trans ?_ (G.pureExpectedPayoff_le_bestResponseValue i σ a)
  exact le_expectedPayoff_of_forall _ _ _ _ fun b _ => inf'_le _ (mem_univ b)

/-- Best-response values are continuous in the profile. -/
theorem continuous_bestResponseValue (G : StrategicGame ι A) (i : ι) :
    Continuous (G.bestResponseValue i) := by
  unfold bestResponseValue pureExpectedPayoff
  refine Continuous.finset_sup'_apply _ fun a _ => ?_
  exact (continuous_expectedPayoff G.payoff i).comp (continuous_id.update i continuous_const)

/-- **Mixed minmax payoff** of player `i`: the infimum, over profiles `σ` in which the other
players mix independently, of player `i`'s best-response value,
`min_{σ₋ᵢ} max_{aᵢ} U_i(aᵢ, σ₋ᵢ)`. The entry `σ i` does not matter (`bestResponseValue_update`)
and the infimum is attained (`exists_minmaxProfile`). This is the minimax value `v_i*` of
Fudenberg and Maskin (1986, §2, p. 536); it excludes correlated punishments. -/
noncomputable def minmaxPayoff (G : StrategicGame ι A) (i : ι) : ℝ :=
  ⨅ σ : (∀ j, StdSimplex ℝ (A j)), G.bestResponseValue i σ

/-- The best-response values of player `i` are bounded below (by the smallest table entry of
`i`), so the infimum defining `minmaxPayoff` is a genuine greatest lower bound. -/
theorem bddBelow_range_bestResponseValue (G : StrategicGame ι A) (i : ι) :
    BddBelow (Set.range (G.bestResponseValue i)) :=
  ⟨_, by rintro _ ⟨σ, rfl⟩; exact G.inf'_payoff_le_bestResponseValue i σ⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- Every game has a mixed profile. -/
theorem nonempty_mixedProfile (G : StrategicGame ι A) : Nonempty (∀ j, StdSimplex ℝ (A j)) :=
  ⟨fun j => have := G.strategy_nonempty j; StdSimplex.single (Classical.arbitrary (A j))⟩

/-- The minmax payoff is at most the best-response value at every profile. -/
theorem minmaxPayoff_le_bestResponseValue (G : StrategicGame ι A) (i : ι)
    (σ : ∀ j, StdSimplex ℝ (A j)) : G.minmaxPayoff i ≤ G.bestResponseValue i σ :=
  ciInf_le (G.bddBelow_range_bestResponseValue i) σ

/-- A lower bound for every best-response value is a lower bound for the minmax payoff. -/
theorem le_minmaxPayoff (G : StrategicGame ι A) (i : ι) {c : ℝ}
    (h : ∀ σ : ∀ j, StdSimplex ℝ (A j), c ≤ G.bestResponseValue i σ) : c ≤ G.minmaxPayoff i :=
  have := G.nonempty_mixedProfile
  le_ciInf h

/-- **The minmax payoff is attained.** There is a profile `σ` (of which only the independent mixed
strategies of the other players matter) at which player `i`'s best-response value equals the
minmax payoff. -/
theorem exists_minmaxProfile (G : StrategicGame ι A) (i : ι) :
    ∃ σ : ∀ j, StdSimplex ℝ (A j), G.bestResponseValue i σ = G.minmaxPayoff i := by
  have hne : Nonempty (∀ j, StdSimplex ℝ (A j)) := G.nonempty_mixedProfile
  obtain ⟨σ, -, hσ⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (G.continuous_bestResponseValue i).continuousOn
  refine ⟨σ, le_antisymm (G.le_minmaxPayoff i fun τ => hσ (Set.mem_univ τ)) ?_⟩
  exact G.minmaxPayoff_le_bestResponseValue i σ

/-- **Punishment** (`∃ σ, ∀ τ`). There is a single profile `σ` of independent mixed strategies
of the other players such that every mixed strategy `τ` of player `i` earns at most the minmax
payoff against it. -/
theorem exists_forall_expectedPayoff_update_le_minmaxPayoff (G : StrategicGame ι A) (i : ι) :
    ∃ σ : ∀ j, StdSimplex ℝ (A j), ∀ τ : StdSimplex ℝ (A i),
      expectedPayoff G.payoff (Function.update σ i τ) i ≤ G.minmaxPayoff i := by
  obtain ⟨σ, hσ⟩ := G.exists_minmaxProfile i
  exact ⟨σ, fun τ => hσ ▸ G.expectedPayoff_update_le_bestResponseValue i σ τ⟩

/-- **Minmax guarantee** (`∀ σ, ∃ a`). For every profile `σ` of independent mixed strategies of
the other players there is a pure action `a` of player `i`, depending on `σ`, that earns at least
the minmax payoff against it: a pure best response
(`exists_pureExpectedPayoff_eq_bestResponseValue`) does. The order of the quantifiers cannot be
swapped in general: in matching pennies no single pure action secures the minmax payoff `0`
against every `σ`. -/
theorem exists_minmaxPayoff_le_pureExpectedPayoff (G : StrategicGame ι A) (i : ι) :
    ∀ σ : ∀ j, StdSimplex ℝ (A j),
      ∃ a : A i, G.minmaxPayoff i ≤ pureExpectedPayoff G.payoff σ i a := by
  intro σ
  obtain ⟨a, ha⟩ := G.exists_pureExpectedPayoff_eq_bestResponseValue i σ
  exact ⟨a, ha ▸ G.minmaxPayoff_le_bestResponseValue i σ⟩

/-- **Nash payoffs are at least the minmax payoffs.** In a mixed Nash equilibrium of a finite
game, every player's expected payoff is at least the player's mixed minmax payoff (the stage-game
case of the bound noted by Fudenberg and Maskin, 1986, §2, p. 536). The reverse inequality fails
in general. -/
theorem minmaxPayoff_le_of_isMixedNash (G : StrategicGame ι A) {σ : ∀ j, StdSimplex ℝ (A j)}
    (hσ : IsMixedNash G.payoff σ) (i : ι) : G.minmaxPayoff i ≤ expectedPayoff G.payoff σ i :=
  (G.minmaxPayoff_le_bestResponseValue i σ).trans
    ((G.isMixedNash_iff_bestResponseValue_le σ).1 hσ i)

/-- **Pure Nash payoffs are at least the minmax payoffs.** At a pure Nash equilibrium `a`, each
player's table payoff is at least the player's mixed minmax payoff. -/
theorem minmaxPayoff_le_payoff_of_isNash (G : StrategicGame ι A) {a : ∀ j, A j}
    (ha : G.IsNash a) (i : ι) : G.minmaxPayoff i ≤ G.payoff i a := by
  refine (G.minmaxPayoff_le_bestResponseValue i fun j => StdSimplex.single (a j)).trans ?_
  rw [bestResponseValue_single]
  exact sup'_le _ _ fun b _ => (G.isNash_iff_update_le a).1 ha i b

/-! ### Pure minmax and maxmin conventions -/

/-- **Pure minmax payoff** of player `i`: `min_{a₋ᵢ} max_{aᵢ} u_i(aᵢ, a₋ᵢ)`, where the other
players are restricted to pure actions (deterministic punishments). Player `i`'s own entry of
the minimizing profile `a` is overwritten by `Function.update a i b` and so does not matter. This
is the convention of Osborne and Rubinstein §8.5. It is never below the mixed minmax payoff
(`minmaxPayoff_le_pureMinmaxPayoff`) and can be strictly above it, as in matching pennies. -/
noncomputable def pureMinmaxPayoff (G : StrategicGame ι A) (i : ι) : ℝ :=
  (univ : Finset (∀ j, A j)).inf' (univ_nonempty_iff.2 (@Pi.instNonempty _ _ G.strategy_nonempty))
    fun a => (univ : Finset (A i)).sup' (univ_nonempty_iff.2 (G.strategy_nonempty i))
      fun b => G.payoff i (Function.update a i b)

/-- Mixing can only help the punishers: the mixed minmax payoff is at most the pure one. -/
theorem minmaxPayoff_le_pureMinmaxPayoff (G : StrategicGame ι A) (i : ι) :
    G.minmaxPayoff i ≤ G.pureMinmaxPayoff i := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_inf'
    (univ_nonempty_iff.2 (@Pi.instNonempty _ _ G.strategy_nonempty))
    fun a => (univ : Finset (A i)).sup' (univ_nonempty_iff.2 (G.strategy_nonempty i))
      fun b => G.payoff i (Function.update a i b)
  rw [pureMinmaxPayoff, ha, ← bestResponseValue_single]
  exact G.minmaxPayoff_le_bestResponseValue i _

/-- **Maxmin (security) payoff** of player `i`: `sup_τ inf_σ U_i(τ, σ₋ᵢ)`, the largest expected
payoff player `i` can guarantee by committing to a mixed strategy `τ` before the others choose
independent mixed strategies. It is at most the minmax payoff (`maxminPayoff_le_minmaxPayoff`);
the two can differ when there are three or more players (Fudenberg and Maskin, 1986, p. 536,
footnote 8). -/
noncomputable def maxminPayoff (G : StrategicGame ι A) (i : ι) : ℝ :=
  ⨆ τ : StdSimplex ℝ (A i),
    ⨅ σ : (∀ j, StdSimplex ℝ (A j)), expectedPayoff G.payoff (Function.update σ i τ) i

/-- Committing first cannot help: the maxmin payoff is at most the minmax payoff. -/
theorem maxminPayoff_le_minmaxPayoff (G : StrategicGame ι A) (i : ι) :
    G.maxminPayoff i ≤ G.minmaxPayoff i := by
  have hne : Nonempty (∀ j, StdSimplex ℝ (A j)) := G.nonempty_mixedProfile
  have := G.strategy_nonempty i
  have hbdd : ∀ τ : StdSimplex ℝ (A i), BddBelow (Set.range fun σ : (∀ j, StdSimplex ℝ (A j)) =>
      expectedPayoff G.payoff (Function.update σ i τ) i) := fun τ =>
    ⟨(univ : Finset (∀ j, A j)).inf'
        (univ_nonempty_iff.2 (@Pi.instNonempty _ _ G.strategy_nonempty)) (G.payoff i), by
      rintro _ ⟨σ, rfl⟩
      exact le_expectedPayoff_of_forall _ _ _ _ fun b _ =>
        inf'_le (G.payoff i) (mem_univ b)⟩
  refine ciSup_le fun τ => G.le_minmaxPayoff i fun σ => ?_
  exact (ciInf_le (hbdd τ) σ).trans (G.expectedPayoff_update_le_bestResponseValue i σ τ)

/-- **Nash payoffs are at least the maxmin security levels.** -/
theorem maxminPayoff_le_of_isMixedNash (G : StrategicGame ι A) {σ : ∀ j, StdSimplex ℝ (A j)}
    (hσ : IsMixedNash G.payoff σ) (i : ι) : G.maxminPayoff i ≤ expectedPayoff G.payoff σ i :=
  (G.maxminPayoff_le_minmaxPayoff i).trans (G.minmaxPayoff_le_of_isMixedNash hσ i)

/-! ### Individual rationality -/

/-- A payoff vector is (weakly) individually rational when it gives every player at least the
mixed minmax payoff. -/
def IsIndividuallyRational (G : StrategicGame ι A) (x : ι → ℝ) : Prop :=
  ∀ i, G.minmaxPayoff i ≤ x i

/-- A payoff vector is strictly individually rational when it gives every player more than the
mixed minmax payoff, as in Fudenberg and Maskin's individually rational set (1986, p. 537). -/
def IsStrictlyIndividuallyRational (G : StrategicGame ι A) (x : ι → ℝ) : Prop :=
  ∀ i, G.minmaxPayoff i < x i

/-- Strict individual rationality implies weak individual rationality; the converse fails, for
example at a Nash payoff equal to the minmax payoff. -/
theorem IsStrictlyIndividuallyRational.isIndividuallyRational {G : StrategicGame ι A}
    {x : ι → ℝ} (h : G.IsStrictlyIndividuallyRational x) : G.IsIndividuallyRational x :=
  fun i => (h i).le

/-- The expected payoff vector of a mixed Nash equilibrium is individually rational. -/
theorem isIndividuallyRational_of_isMixedNash (G : StrategicGame ι A)
    {σ : ∀ j, StdSimplex ℝ (A j)} (hσ : IsMixedNash G.payoff σ) :
    G.IsIndividuallyRational fun i => expectedPayoff G.payoff σ i :=
  G.minmaxPayoff_le_of_isMixedNash hσ

/-- **Strict domination of a Nash payoff implies strict individual rationality.** If `x`
strictly exceeds, for every player, the expected payoff of a mixed Nash equilibrium `σ`, then
`x` is strictly individually rational. -/
theorem isStrictlyIndividuallyRational_of_isMixedNash_of_lt (G : StrategicGame ι A)
    {σ : ∀ j, StdSimplex ℝ (A j)} (hσ : IsMixedNash G.payoff σ) {x : ι → ℝ}
    (hx : ∀ i, expectedPayoff G.payoff σ i < x i) : G.IsStrictlyIndividuallyRational x :=
  fun i => (G.minmaxPayoff_le_of_isMixedNash hσ i).trans_lt (hx i)

end StrategicGame

/-! ### Two-player games as bimatrix games -/

namespace MixedNashExistence

open Convexity

/-- **Two-player expected payoffs are bilinear forms.** With two players, the expected payoff of
player `i` under independent mixing is the bimatrix payoff `xᵀ C y` of the matrix
`C a b = u i (a, b)`. -/
theorem expectedPayoff_fin_two {A : Fin 2 → Type*} [∀ j, Fintype (A j)]
    (u : Fin 2 → (∀ j, A j) → ℝ) (σ : ∀ j, StdSimplex ℝ (A j)) (i : Fin 2) :
    expectedPayoff u σ i =
      LemkeHowsonWanted.bilinPayoff (fun a b => u i ((piFinTwoEquiv A).symm (a, b))) (σ 0)
        (σ 1) := by
  unfold expectedPayoff LemkeHowsonWanted.bilinPayoff
  rw [← (piFinTwoEquiv A).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.prod_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  ring

end MixedNashExistence

end MathlibExt.GameTheory
