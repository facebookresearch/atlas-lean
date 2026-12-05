/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.GameTheory.MixedNashExistence
public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-!
# Player symmetry and symmetric Nash equilibrium

With a common action set, player symmetry means that relabelling players relabels their
payoffs. Relabelling also preserves expected payoffs under independent mixed play. At a
constant mixed profile in a player-symmetric finite game, checking one player's unilateral
deviations suffices to check Nash equilibrium.

In a square bimatrix game the column player's payoff matrix is the transpose of the row
player's in the symmetric case. A symmetric equilibrium is then a Nash pair on the diagonal,
and the two best-response conditions are equivalent. Neither characterization asserts
existence of a symmetric equilibrium.

## References

* J. Nash, "Non-Cooperative Games", *Annals of Mathematics* 54 (1951), 286–295,
  "Symmetries of Games", pp. 288–289 (specialized here to player relabellings).
* C. H. Papadimitriou, "The Complexity of Finding Nash Equilibria", *Algorithmic Game
  Theory*, Cambridge University Press, 2007, Example 2.2, pp. 30–31, and §2.3.1, p. 34.
-/

namespace MathlibExt.GameTheory

open Convexity MixedNashExistence
open scoped BigOperators

namespace StrategicGame

variable {ι X : Type*} {G : StrategicGame ι fun _ ↦ X}

/-- A strategic game with a common action set is player-symmetric when a permutation of the
profile's coordinates permutes payoffs in the same way. -/
def IsPlayerSymmetric (G : StrategicGame ι fun _ ↦ X) : Prop :=
  ∀ (π : Equiv.Perm ι) (s : ι → X) (i : ι), G.payoff i (s ∘ π) = G.payoff (π i) s

/-- A mixed profile is symmetric when every pair of players uses the same mixed strategy. -/
def IsSymmetricMixedProfile (σ : ι → StdSimplex ℝ X) : Prop :=
  ∀ i j, σ i = σ j

/-- In a player-symmetric finite game, relabelling an independent mixed profile relabels the
expected payoffs in the same way as at each pure profile. -/
theorem IsPlayerSymmetric.expectedPayoff_comp_perm [Fintype ι] [DecidableEq ι] [Fintype X]
    (hG : G.IsPlayerSymmetric) (π : Equiv.Perm ι) (σ : ι → StdSimplex ℝ X) (i : ι) :
    expectedPayoff G.payoff (σ ∘ π) i = expectedPayoff G.payoff σ (π i) := by
  unfold expectedPayoff
  let e : (ι → X) ≃ (ι → X) := Equiv.arrowCongr π.symm (Equiv.refl X)
  symm
  apply Fintype.sum_equiv e
  intro a
  change (∏ j, (σ j).weights (a j)) * G.payoff (π i) a =
    (∏ j, (σ (π j)).weights (a (π j))) * G.payoff i (a ∘ π)
  rw [hG π a i]
  congr 1
  exact Fintype.prod_equiv π.symm _ _ (by intro j; simp)

/-- A symmetric mixed Nash equilibrium is a Nash equilibrium in which all players use
the same mixed strategy. -/
def IsSymmetricMixedNash [Fintype ι] [DecidableEq ι] [Fintype X]
    (G : StrategicGame ι fun _ ↦ X) (σ : ι → StdSimplex ℝ X) : Prop :=
  IsSymmetricMixedProfile σ ∧ IsMixedNash G.payoff σ

private theorem update_comp_perm [DecidableEq ι] {Y : Type*} (σ : ι → Y) (π : Equiv.Perm ι)
    (i : ι) (x : Y) : Function.update σ (π i) x ∘ π = Function.update (σ ∘ π) i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.comp_apply, Function.update_of_ne h, Function.update_of_ne (π.injective.ne h)]

/-- In a player-symmetric game, a constant mixed profile is a symmetric Nash equilibrium if
and only if the given player cannot improve by a unilateral mixed deviation. -/
theorem IsPlayerSymmetric.isSymmetricMixedNash_const_iff [Fintype ι] [DecidableEq ι] [Fintype X]
    (hG : G.IsPlayerSymmetric) (k : ι) (x : StdSimplex ℝ X) :
    G.IsSymmetricMixedNash (fun _ ↦ x) ↔
      ∀ y : StdSimplex ℝ X,
        expectedPayoff G.payoff (Function.update (fun _ ↦ x) k y) k ≤
          expectedPayoff G.payoff (fun _ ↦ x) k := by
  refine ⟨fun h ↦ h.2 k, fun h ↦ ⟨fun _ _ ↦ rfl, ?_⟩⟩
  intro i y
  let π : Equiv.Perm ι := Equiv.swap i k
  have hπ : π i = k := Equiv.swap_apply_left _ _
  have hu := hG.expectedPayoff_comp_perm π (Function.update (fun _ ↦ x) (π i) y) i
  rw [update_comp_perm, hπ] at hu
  have hx : expectedPayoff G.payoff (fun _ ↦ x) i = expectedPayoff G.payoff (fun _ ↦ x) k := by
    have he := hG.expectedPayoff_comp_perm π (fun _ ↦ x) i
    have hconst : ((fun _ : ι ↦ x) ∘ π) = fun _ ↦ x := rfl
    rw [hconst, hπ] at he
    exact he
  exact hu.trans_le ((h y).trans_eq hx.symm)

end StrategicGame

namespace LemkeHowsonWanted

variable {X : Type*}

/-- A bimatrix game with the same row and column actions is symmetric when the second
payoff matrix is the transpose of the first. -/
def IsSymmetricBimatrixGame (A B : X → X → ℝ) : Prop := B = fun i j ↦ A j i

/-- A strategy is a symmetric Nash equilibrium of `(A, Aᵀ)` when the diagonal pair `(x, x)`
is a bimatrix Nash equilibrium. -/
def IsSymmetricBimatrixNash [Fintype X] (A : X → X → ℝ) (x : StdSimplex ℝ X) : Prop :=
  IsBimatrixNash A (fun i j ↦ A j i) x x

private theorem bilinPayoff_transpose [Fintype X] (A : X → X → ℝ) (x y : StdSimplex ℝ X) :
    bilinPayoff (fun i j ↦ A j i) y x = bilinPayoff A x y := by
  unfold bilinPayoff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- At a diagonal strategy pair of `(A, Aᵀ)`, the row player's best-response inequality
characterizes symmetric Nash equilibrium; it is also the column player's inequality. -/
theorem isSymmetricBimatrixNash_iff [Fintype X] (A : X → X → ℝ) (x : StdSimplex ℝ X) :
    IsSymmetricBimatrixNash A x ↔ ∀ y : StdSimplex ℝ X, bilinPayoff A y x ≤ bilinPayoff A x x := by
  simp only [IsSymmetricBimatrixNash, IsBimatrixNash, bilinPayoff_transpose, and_self]

end LemkeHowsonWanted

end MathlibExt.GameTheory
