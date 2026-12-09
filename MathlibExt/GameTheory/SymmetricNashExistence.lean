/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SymmetricGame
import MathlibExt.Analysis.Convex.KakutaniFixedPoint
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Nash's symmetric equilibrium theorem

Every finite player-symmetric game with a nonempty common action set has a symmetric mixed Nash
equilibrium, and every symmetric bimatrix game has a symmetric Nash equilibrium
(`exists_isSymmetricMixedNash`).

## Main results

* `exists_isSymmetricMixedNash`: symmetric equilibria of player-symmetric games and of symmetric
  bimatrix games.

## Implementation notes

Nash shows that the map of his existence proof sends the convex set of symmetric profiles into
itself. Here Kakutani's theorem (`MathlibExt.Analysis.Convex.KakutaniFixedPoint.exists_mem_self`)
is applied on the simplex of mixed strategies instead: to a strategy `w` it assigns the best
responses of one fixed player when all the others use `w`. That player's payoff is jointly
continuous and affine in its own strategy, so the best responses form a nonempty convex set and
the correspondence has a closed graph. At a fixed point `w` is a best response to itself, and in
a player-symmetric game that makes the constant profile `w` a Nash equilibrium
(`StrategicGame.IsPlayerSymmetric.isSymmetricMixedNash_const_iff`). The bimatrix case is the same
argument for the payoff `yᵀ A x` of a deviation `y` against `x`.

## References

* J. F. Nash, *Non-cooperative games*, PhD thesis, Princeton University (1950) (the version read):
  §4, Theorem 4. The journal version, J. Nash, *Non-cooperative games*, Annals of Mathematics 54
  (1951), was not read.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.SymmetricNashExistence

open Convexity Finset MixedNashExistence
open LemkeHowsonWanted (bilinPayoff IsSymmetricBimatrixNash isSymmetricBimatrixNash_iff
  bilinPayoff_eq_left)

variable {X : Type*} [Fintype X]

-- The probability vectors on `X`.
private def simplex (X : Type*) [Fintype X] : Set (X → ℝ) := {w | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1}

private theorem convex_simplex : Convex ℝ (simplex X) := by
  intro u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ a b ha hb hab
  refine ⟨fun k => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu k)) (mul_nonneg hb (hv k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hu', hv',
      mul_one, hab]

private theorem isCompact_simplex : IsCompact (simplex X) := by
  have hclosed : IsClosed (simplex X) := by
    have : simplex X = (⋂ k, {w : X → ℝ | 0 ≤ w k}) ∩ {w | ∑ k, w k = 1} := by
      ext w
      simp [simplex]
    rw [this]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : X → ℝ)) (r := 1)).subset fun w ⟨hw, hw'⟩ => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (hw k), ← hw']
  exact single_le_sum (fun k _ => hw k) (mem_univ k)

private theorem simplex_nonempty [Nonempty X] : (simplex X).Nonempty := by
  classical
  obtain ⟨k⟩ := ‹Nonempty X›
  refine ⟨fun l => if l = k then 1 else 0, fun l => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp

-- A continuous function, affine in its second argument, has a point of the simplex that is a best
-- response to itself.
private theorem exists_mem_isMax [Nonempty X] (F : (X → ℝ) → (X → ℝ) → ℝ)
    (hF : Continuous fun q : (X → ℝ) × (X → ℝ) => F q.1 q.2)
    (hlin : ∀ w u v, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      F w (a • u + b • v) = a * F w u + b * F w v) :
    ∃ w ∈ simplex X, ∀ v ∈ simplex X, F w v ≤ F w w := by
  classical
  set K := simplex X with hK_def
  have hK : IsCompact K := isCompact_simplex
  have hKcv : Convex ℝ K := convex_simplex
  have hKne : K.Nonempty := simplex_nonempty
  let Φ : (X → ℝ) → Set (X → ℝ) := fun w => {v | v ∈ K ∧ ∀ v' ∈ K, F w v' ≤ F w v}
  have hcont2 : ∀ w, Continuous fun v => F w v := fun w =>
    hF.comp (continuous_const.prodMk continuous_id)
  have hcont1 : ∀ v, Continuous fun q : (X → ℝ) × (X → ℝ) => F q.1 v := fun v =>
    hF.comp (continuous_fst.prodMk continuous_const)
  have hne : ∀ w ∈ K, (Φ w).Nonempty := by
    intro w _
    obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hKne (hcont2 w).continuousOn
    exact ⟨v, hv, fun v' hv' => hmax hv'⟩
  have hcv : ∀ w ∈ K, Convex ℝ (Φ w) := by
    intro w _ u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ a b ha hb hab
    refine ⟨hKcv hu hv ha hb hab, fun v' hv'' => ?_⟩
    rw [hlin w u v a b ha hb hab]
    have h1 := mul_le_mul_of_nonneg_left (hu' v' hv'') ha
    have h2 := mul_le_mul_of_nonneg_left (hv' v' hv'') hb
    have h3 : a * F w v' + b * F w v' = F w v' := by rw [← add_mul, hab, one_mul]
    linarith
  have hsub : ∀ w ∈ K, Φ w ⊆ K := fun w _ v hv => hv.1
  have hgraph : IsClosed {q : (X → ℝ) × (X → ℝ) | q.1 ∈ K ∧ q.2 ∈ Φ q.1} := by
    have : {q : (X → ℝ) × (X → ℝ) | q.1 ∈ K ∧ q.2 ∈ Φ q.1} =
        (K ×ˢ K) ∩ ⋂ v ∈ K, {q | F q.1 v ≤ F q.1 q.2} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_iInter, Φ]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [this]
    exact (hK.prod hK).isClosed.inter (isClosed_biInter fun v _ => isClosed_le (hcont1 v) hF)
  obtain ⟨w, hwK, hw⟩ := MathlibExt.Analysis.Convex.KakutaniFixedPoint.exists_mem_self hK hKcv
    hKne hne hcv hsub hgraph
  exact ⟨w, hwK, hw.2⟩

-- The strategy with the given weights.
private noncomputable def ofWeights (w : X → ℝ) (hw : w ∈ simplex X) : StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg k := by simpa using hw.1 k
  total := by simpa [Finsupp.sum_fintype] using hw.2

private theorem ofWeights_weights (w : X → ℝ) (hw : w ∈ simplex X) (k : X) :
    (ofWeights w hw).weights k = w k := by
  simp [ofWeights]

private theorem weights_mem (x : StdSimplex ℝ X) : (fun k => x.weights k) ∈ simplex X :=
  ⟨fun k => x.weights_nonneg k, x.total_of_fintype⟩

section Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The expected payoff of player `k` playing `v` while every other player plays `w`.
private noncomputable def dev (G : StrategicGame ι fun _ ↦ X) (k : ι) (w v : X → ℝ) : ℝ :=
  ∑ a : ι → X, (∏ j, if j = k then v (a j) else w (a j)) * G.payoff k a

private theorem continuous_dev (G : StrategicGame ι fun _ ↦ X) (k : ι) :
    Continuous fun q : (X → ℝ) × (X → ℝ) => dev G k q.1 q.2 := by
  unfold dev
  refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun j _ => ?_
  split_ifs
  · exact (continuous_apply _).comp continuous_snd
  · exact (continuous_apply _).comp continuous_fst

private theorem dev_affine (G : StrategicGame ι fun _ ↦ X) (k : ι) (w u v : X → ℝ) (a b : ℝ) :
    dev G k w (a • u + b • v) = a * dev G k w u + b * dev G k w v := by
  unfold dev
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k,
    Fintype.prod_eq_mul_prod_compl k]
  have hne : ∀ j ∈ ({k}ᶜ : Finset ι), ¬ j = k := fun j hj => by simpa using hj
  simp only [prod_ite_of_false hne, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem expectedPayoff_update_eq_dev (G : StrategicGame ι fun _ ↦ X) (k : ι)
    (x y : StdSimplex ℝ X) :
    expectedPayoff G.payoff (Function.update (fun _ ↦ x) k y) k =
      dev G k (fun l => x.weights l) (fun l => y.weights l) := by
  unfold expectedPayoff dev
  refine sum_congr rfl fun a _ => ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j = k
  · subst hj
    simp
  · simp [hj]

private theorem expectedPayoff_const_eq_dev (G : StrategicGame ι fun _ ↦ X) (k : ι)
    (x : StdSimplex ℝ X) :
    expectedPayoff G.payoff (fun _ ↦ x) k =
      dev G k (fun l => x.weights l) (fun l => x.weights l) := by
  rw [← expectedPayoff_update_eq_dev]
  congr 1
  funext j
  by_cases hj : j = k
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

end Game

/-- **Nash's symmetric equilibrium theorem.** Let $X$ be a nonempty finite set.
* Every finite game in which all players have the action set $X$ and which is player-symmetric
  has a symmetric mixed Nash equilibrium: a mixed Nash equilibrium in which every player uses the
  same mixed strategy. Player symmetry means that relabelling the players of a pure profile
  relabels their payoffs in the same way: $u_i(s \circ \pi) = u_{\pi(i)}(s)$ for every
  permutation $\pi$ of the players, every profile $s$ and every player $i$.
* In particular every symmetric bimatrix game $(A, A^\top)$ on $X$ has a symmetric Nash
  equilibrium: a mixed strategy $x$ such that $(x, x)$ is a Nash equilibrium.

Here games are `StrategicGame`s, player symmetry is `StrategicGame.IsPlayerSymmetric`, a symmetric
mixed Nash equilibrium is `StrategicGame.IsSymmetricMixedNash`, and the bimatrix form is
`LemkeHowsonWanted.IsSymmetricBimatrixNash`.

Source's version: Nash proves that every finite game has an equilibrium point that is invariant
under all symmetries of the game, the permutations of the pure strategies that permute the
players and preserve the payoffs, by showing that the map of his existence proof sends the convex
set of invariant profiles into itself. The relabellings of the players of a player-symmetric game
are such symmetries, and the deduction of the two statements here is derived here.

Source: J. F. Nash, *Non-cooperative games*, PhD thesis, Princeton University (1950) (the version
read), <https://library.princeton.edu/special-collections/sites/default/files/Non-Cooperative_Games_Nash.pdf>:
§4, Theorem 4 (pp. 7–8). The journal version, J. Nash, *Non-cooperative games*, Annals of
Mathematics 54(2) (1951), 286–295, was not read. -/
public theorem exists_isSymmetricMixedNash {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty X] :
    (∀ G : StrategicGame ι (fun _ ↦ X), G.IsPlayerSymmetric →
      ∃ σ : ι → StdSimplex ℝ X, G.IsSymmetricMixedNash σ) ∧
    ∀ A : X → X → ℝ, ∃ x : StdSimplex ℝ X, IsSymmetricBimatrixNash A x := by
  classical
  refine ⟨fun G hG => ?_, fun A => ?_⟩
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨k⟩⟩
    · exact ⟨isEmptyElim, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    obtain ⟨w, hw, hmax⟩ := exists_mem_isMax (dev G k) (continuous_dev G k)
      fun w u v a b _ _ _ => dev_affine G k w u v a b
    set x := ofWeights w hw
    have hxw : (fun l => x.weights l) = w := funext fun l => ofWeights_weights w hw l
    refine ⟨fun _ ↦ x, (hG.isSymmetricMixedNash_const_iff k x).2 fun y => ?_⟩
    rw [expectedPayoff_update_eq_dev, expectedPayoff_const_eq_dev, hxw]
    exact hmax _ (weights_mem y)
  · let F : (X → ℝ) → (X → ℝ) → ℝ := fun w v => ∑ i, v i * ∑ j, A i j * w j
    have hF : Continuous fun q : (X → ℝ) × (X → ℝ) => F q.1 q.2 := by
      refine continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul ?_
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_fst)
    have hlin : ∀ w u v, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        F w (a • u + b • v) = a * F w u + b * F w v := by
      intro w u v a b _ _ _
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    obtain ⟨w, hw, hmax⟩ := exists_mem_isMax F hF hlin
    set x := ofWeights w hw
    have hxw : (fun l => x.weights l) = w := funext fun l => ofWeights_weights w hw l
    refine ⟨x, (isSymmetricBimatrixNash_iff A x).2 fun y => ?_⟩
    rw [bilinPayoff_eq_left, bilinPayoff_eq_left]
    have h := hmax _ (weights_mem y)
    simp only [F, ← hxw] at h
    exact h

end MathlibExt.GameTheory.SymmetricNashExistence
