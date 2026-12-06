/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.Convex.KarushKuhnTucker
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Monotone games and their variational-inequality characterization

A continuous game has finitely many players `i : ι`; player `i` chooses an action in a set
`X i` of a real Hilbert space `E i` and pays the cost `f i x`, a function of the action profile
`x : ∀ i, E i`. Its gradient operator `F x = (∇_{x_i} f_i(x))_i` collects, for each player, the
gradient of the player's cost in the player's own action; it takes values in the Euclidean
product `PiLp 2 E`, whose inner product is the sum of the players' inner products. Action
profiles in `Set.univ.pi X` are the joint actions `𝒵 = ∏ i, X i`.

## Main definitions

* `IsContinuousGame X f`: the action sets are nonempty, compact and convex, the costs are
  continuously differentiable, and each cost is convex in the player's own action.
* `gradientOperator f x`: the gradient operator `F`.
* `IsMonotone X f`: `⟨F x - F y, x - y⟩ ≥ 0` for all joint actions `x`, `y`.
* `IsSmooth X f L`: `‖F x - F y‖ ≤ L ‖x - y‖` for all joint actions `x`, `y`.
* `IsNashEquilibrium X f x`: no player lowers its cost by changing its own action.
* `SolvesVariationalInequality X f x`: `⟨F x, y - x⟩ ≥ 0` for all joint actions `y`.

## Main results

* `isNashEquilibrium_iff_solvesVariationalInequality`: for convex action sets, costs convex in
  the player's own action and differentiable in it at `x`, `x` is a Nash equilibrium if and only
  if it solves the variational inequality.
* `isMonotone_of_zeroSum`: a two-player zero-sum game whose payoff is convex in the first
  player's action and concave in the second's is monotone.

## Implementation notes

Cai, Oikonomou and Zheng (Appendix A) define a continuous game with players `1, …, N`, closed
convex action sets `X_i ⊆ ℝ^{n_i}` and costs `f_i : ∏ X_j → ℝ`; a Nash equilibrium is a profile
`x*` with `f_i(x*) ≤ f_i(x_i', x*_{-i})` for every player `i` and action `x_i'`; the operator is
`F(x) = (∇_{x_1} f_1(x), …, ∇_{x_N} f_N(x))`, and the game is monotone when
`⟨F(x) - F(x'), x - x'⟩ ≥ 0` on `∏ X_j`. They recall that the Nash equilibria of a monotone
game are the solutions of its variational inequality, without listing hypotheses or giving a
proof; the hypotheses of `isNashEquilibrium_iff_solvesVariationalInequality` are those its proof
uses. In their Section 2 an operator `F` is `L`-Lipschitz when
`‖F(z) - F(z')‖ ≤ L ‖z - z'‖`, and the variational inequality asks for `z*` with
`⟨F(z*), z* - z⟩ ≤ 0` for every `z`. Here the players form any finite type, the action spaces are
any real Hilbert spaces (`ℝ^{n_i}` with its dot product is one), and the costs are defined on the
whole product `∀ i, E i`; the definitions only look at their values and partial derivatives at
joint actions. A cost that is continuously differentiable on an open neighbourhood of the compact
set `∏ X_j` agrees there with a continuously differentiable function on the whole product, by a
smooth cutoff. The gradient of a cost in a player's own action is taken to be `0` where that cost
is not differentiable in it.

Compactness and nonemptiness of the action sets are not used by the two theorems: they matter for
the existence of equilibria. In the characterization, a Nash equilibrium solves the variational
inequality as soon as the action sets are convex, with no differentiability or convexity of the
costs (at a point where a cost is not differentiable in the player's own action its partial
gradient is `0`); the converse uses that each cost is convex in the player's own action and
differentiable in it at `x`. For the zero-sum game, Cai, Oikonomou and Zheng (Appendix A) state
that `F(x, y) = (∇_x f(x, y), -∇_y f(x, y))` is monotone and Lipschitz for smooth `f` convex in
`x` and concave in `y`, citing Facchinei and Pang (2007); monotonicity is proved here from the
first-order inequalities of convex and concave functions, using only differentiability of `f` in
each player's action at the joint actions.

## References

* Y. Cai, A. Oikonomou and W. Zheng, *Finite-time last-iterate convergence for learning in
  multi-player games*, NeurIPS 2022; numbering of the full version arXiv:2204.09228v3 (the
  version read): Section 2 (variational inequality, monotone and `L`-Lipschitz operators) and
  Appendix A ("Min-Max Saddle Points" and "Equilibria of Monotone Games").
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace MathlibExt.GameTheory.MonotoneGame

-- The inner product of a gradient with a vector is the derivative applied to the vector.
private theorem inner_gradient {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (g : F → ℝ) (a v : F) : ⟪gradient g a, v⟫_ℝ = fderiv ℝ g a v :=
  InnerProductSpace.toDual_symm_apply

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- **Continuous game with convex costs.** The action sets `X i` and costs `f i` of the players
`i : ι` form a continuous game when every `X i` is nonempty, compact and convex, every cost
`f i : (∀ j, E j) → ℝ` is continuously differentiable, and at every joint action `x`, with
`x j ∈ X j` for all `j`, the cost `a ↦ f i (x with x i replaced by a)` is convex on `X i`.

Source: introduced here, generalizing the continuous game of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, numbering of arXiv:2204.09228v3 (the version read), Appendix A; the module notes
give the source's version. -/
structure IsContinuousGame (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ) : Prop where
  /-- Every action set is nonempty. -/
  nonempty : ∀ i, (X i).Nonempty
  /-- Every action set is compact. -/
  isCompact : ∀ i, IsCompact (X i)
  /-- Every action set is convex. -/
  convex : ∀ i, Convex ℝ (X i)
  /-- Every cost is continuously differentiable. -/
  contDiff : ∀ i, ContDiff ℝ 1 (f i)
  /-- Every cost is convex in the player's own action. -/
  convexOn : ∀ i, ∀ x ∈ univ.pi X, ConvexOn ℝ (X i) fun a => f i (Function.update x i a)

/-- **Gradient operator of a game.** For costs `f i : (∀ j, E j) → ℝ`, the operator
`F x = (∇_{x_i} f_i(x))_i` in the Euclidean product `PiLp 2 E`, whose component `i` is the
gradient at `x i` of `a ↦ f i (x with x i replaced by a)`, taken to be `0` where that function is
not differentiable.

Source: introduced here, generalizing the operator `F` of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, numbering of arXiv:2204.09228v3 (the version read), Appendix A; the module notes
give the source's version. -/
noncomputable def gradientOperator (f : ι → (∀ i, E i) → ℝ) (x : ∀ i, E i) : PiLp 2 E :=
  WithLp.toLp 2 fun i => gradient (fun a => f i (Function.update x i a)) (x i)

/-- **Monotone game.** The game with action sets `X i` and costs `f i` is monotone when
`0 ≤ ⟪F x - F y, x - y⟫` for all `x`, `y` with `x i, y i ∈ X i` for every `i`, where `F` is the
gradient operator and the inner product is that of `PiLp 2 E`, the sum of the players' inner
products.

Source: introduced here, generalizing the monotone games of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, numbering of arXiv:2204.09228v3 (the version read), Appendix A; the module notes
give the source's version. -/
def IsMonotone (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ) : Prop :=
  ∀ x ∈ univ.pi X, ∀ y ∈ univ.pi X,
    0 ≤ ⟪gradientOperator f x - gradientOperator f y, WithLp.toLp 2 x - WithLp.toLp 2 y⟫_ℝ

/-- **Smooth game.** The game with action sets `X i` and costs `f i` is `L`-smooth when
`‖F x - F y‖ ≤ L ‖x - y‖` for all `x`, `y` with `x i, y i ∈ X i` for every `i`, where `F` is the
gradient operator and both norms are those of `PiLp 2 E`.

Source: introduced here, generalizing the `L`-Lipschitz operators of Y. Cai, A. Oikonomou and
W. Zheng, NeurIPS 2022, numbering of arXiv:2204.09228v3 (the version read), Section 2; the module
notes give the source's version. -/
def IsSmooth (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ univ.pi X, ∀ y ∈ univ.pi X,
    ‖gradientOperator f x - gradientOperator f y‖ ≤ L * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖

/-- **Nash equilibrium of a continuous game.** A joint action `x`, with `x i ∈ X i` for every
`i`, is a Nash equilibrium when `f i x ≤ f i (x with x i replaced by a)` for every player `i` and
every `a ∈ X i`.

Source: introduced here, generalizing the Nash equilibria of Y. Cai, A. Oikonomou and W. Zheng,
NeurIPS 2022, numbering of arXiv:2204.09228v3 (the version read), Appendix A; the module notes
give the source's version. -/
def IsNashEquilibrium (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ) (x : ∀ i, E i) : Prop :=
  x ∈ univ.pi X ∧ ∀ i, ∀ a ∈ X i, f i x ≤ f i (Function.update x i a)

/-- **Variational inequality of a game.** A joint action `x`, with `x i ∈ X i` for every `i`,
solves the variational inequality of the game when `0 ≤ ⟪F x, y - x⟫` for every `y` with
`y i ∈ X i` for every `i`, where `F` is the gradient operator and the inner product is that of
`PiLp 2 E`.

Source: introduced here, generalizing the variational inequality of Y. Cai, A. Oikonomou and
W. Zheng, NeurIPS 2022, numbering of arXiv:2204.09228v3 (the version read), Section 2,
inequality (3); the module notes give the source's version. -/
def SolvesVariationalInequality (X : ∀ i, Set (E i)) (f : ι → (∀ i, E i) → ℝ)
    (x : ∀ i, E i) : Prop :=
  x ∈ univ.pi X ∧ ∀ y ∈ univ.pi X, 0 ≤ ⟪gradientOperator f x, WithLp.toLp 2 y - WithLp.toLp 2 x⟫_ℝ

-- The inner product of the gradient operator with a deviation of player `i` alone is player
-- `i`'s directional derivative.
private theorem inner_gradientOperator_update (f : ι → (∀ i, E i) → ℝ) (x : ∀ i, E i) (i : ι)
    (a : E i) :
    ⟪gradientOperator f x, WithLp.toLp 2 (Function.update x i a) - WithLp.toLp 2 x⟫_ℝ =
      fderiv ℝ (fun b => f i (Function.update x i b)) (x i) (a - x i) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp only [gradientOperator, PiLp.sub_apply, PiLp.toLp_apply, Function.update_self]
    exact InnerProductSpace.toDual_symm_apply
  · intro j _ hj
    simp [PiLp.sub_apply, Function.update_of_ne hj]
  · simp

-- With a convex action set, a cost minimized over it in the player's own action has a
-- nonnegative directional derivative towards every action of the set.
private theorem fderiv_nonneg_of_isMinOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {s : Set F} {x a : F} (hs : Convex ℝ s) (hx : x ∈ s) (ha : a ∈ s)
    (hmin : IsMinOn g s x) : 0 ≤ fderiv ℝ g x (a - x) := by
  by_cases hd : DifferentiableAt ℝ g x
  · exact (hmin.isLocalMinOn).hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hs.segment_subset hx ha))
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- **Nash equilibria are the solutions of the variational inequality.** Let the action sets
`X i` be convex, and at the joint action `x` let every cost `a ↦ f i (x with x i replaced by a)`
be convex on `X i` and differentiable at `x i`. Then `x` is a Nash equilibrium if and only if
`0 ≤ ⟪F x, y - x⟫` for every joint action `y`, where `F` is the gradient operator.

Source: Y. Cai, A. Oikonomou and W. Zheng, NeurIPS 2022, numbering of arXiv:2204.09228v3 (the
version read), Appendix A ("Equilibria of Monotone Games"). -/
theorem isNashEquilibrium_iff_solvesVariationalInequality {X : ∀ i, Set (E i)}
    {f : ι → (∀ i, E i) → ℝ} {x : ∀ i, E i}
    (hcvx : ∀ i, ConvexOn ℝ (X i) fun a => f i (Function.update x i a))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun a => f i (Function.update x i a)) (x i)) :
    IsNashEquilibrium X f x ↔ SolvesVariationalInequality X f x := by
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    have hmin : IsMinOn (fun a => f i (Function.update x i a)) (X i) (x i) := fun a ha => by
      simpa only [Set.mem_ofPred_eq, Function.update_eq_self] using hne i a ha
    have h := fderiv_nonneg_of_isMinOn (hcvx i).1 (hx i (mem_univ i)) (hy i (mem_univ i)) hmin
    simp only [gradientOperator, PiLp.sub_apply, PiLp.toLp_apply]
    exact h.trans_eq InnerProductSpace.toDual_symm_apply.symm
  · rintro ⟨hx, hvi⟩
    refine ⟨hx, fun i a ha => ?_⟩
    have hupd : Function.update x i a ∈ univ.pi X := fun j _ => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using ha
      · simpa [Function.update_of_ne hj] using hx j (mem_univ j)
    have h1 := hvi _ hupd
    rw [inner_gradientOperator_update] at h1
    have h2 := (hcvx i).add_fderiv_sub_le (hx i (mem_univ i)) ha (hdiff i)
    simp only [Function.update_eq_self] at h2
    linarith

end General

section ZeroSum

variable {E : Fin 2 → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]

/-- **Two-player zero-sum games with a convex-concave payoff are monotone.** Let two players
`0` and `1` have action sets `X 0` and `X 1` and costs `f 0` and `f 1 = -f 0`. If at every joint
action `z`, with `z 0 ∈ X 0` and `z 1 ∈ X 1`, the payoff `f 0` is convex on `X 0` and
differentiable at `z 0` in player `0`'s action, and concave on `X 1` and differentiable at `z 1`
in player `1`'s action, then the game is monotone.

Source: Y. Cai, A. Oikonomou and W. Zheng, NeurIPS 2022, numbering of arXiv:2204.09228v3 (the
version read), Appendix A ("Min-Max Saddle Points"). -/
theorem isMonotone_of_zeroSum {X : ∀ i, Set (E i)} {f : Fin 2 → (∀ i, E i) → ℝ}
    (hzs : ∀ z, f 1 z = -f 0 z)
    (hconv : ∀ z ∈ univ.pi X, ConvexOn ℝ (X 0) fun a => f 0 (Function.update z 0 a))
    (hconc : ∀ z ∈ univ.pi X, ConcaveOn ℝ (X 1) fun b => f 0 (Function.update z 1 b))
    (hdiff : ∀ z ∈ univ.pi X, ∀ i,
      DifferentiableAt ℝ (fun a => f 0 (Function.update z i a)) (z i)) :
    IsMonotone X f := by
  intro z hz w hw
  -- First-order inequalities of the convex and concave sections of the payoff.
  have hcx : ∀ u ∈ univ.pi X, ∀ v ∈ univ.pi X,
      f 0 u + fderiv ℝ (fun a => f 0 (Function.update u 0 a)) (u 0) (v 0 - u 0) ≤
        f 0 (Function.update u 0 (v 0)) := fun u hu v hv => by
    simpa only [Function.update_eq_self] using
      (hconv u hu).add_fderiv_sub_le (hu 0 (mem_univ 0)) (hv 0 (mem_univ 0)) (hdiff u hu 0)
  have hcc : ∀ u ∈ univ.pi X, ∀ v ∈ univ.pi X,
      f 0 (Function.update u 1 (v 1)) ≤
        f 0 u + fderiv ℝ (fun b => f 0 (Function.update u 1 b)) (u 1) (v 1 - u 1) :=
    fun u hu v hv => by
      have h := (hconc u hu).neg.add_fderiv_sub_le (hu 1 (mem_univ 1)) (hv 1 (mem_univ 1))
        (hdiff u hu 1).neg
      simp only [Pi.neg_apply, Function.update_eq_self, fderiv_neg, neg_apply] at h
      linarith
  -- For two players, changing one player's action in `z` to that of `w` is changing the other
  -- player's action in `w` to that of `z`.
  have h01 : Function.update z 0 (w 0) = Function.update w 1 (z 1) := by
    funext j
    fin_cases j <;> simp
  have h10 : Function.update z 1 (w 1) = Function.update w 0 (z 0) := by
    funext j
    fin_cases j <;> simp
  have h1 := hcx z hz w hw
  have h2 := hcx w hw z hz
  have h3 := hcc z hz w hw
  have h4 := hcc w hw z hz
  rw [h01] at h1
  rw [h10] at h3
  simp only [gradientOperator, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    inner_sub_left, inner_gradient, hzs, fderiv_fun_neg, neg_apply, map_sub] at h1 h2 h3 h4 ⊢
  linarith

end ZeroSum

end MathlibExt.GameTheory.MonotoneGame
