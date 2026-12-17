/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.TwoProverGame
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Parallel repetition of a two-prover game

The `n`-fold parallel repetition of a two-prover one-round game asks `n` independent question
pairs at once and accepts exactly when every coordinate is accepted.

## Main definitions

* `Cslib.ParallelRepetitionWanted.parallelRepetition`: the repeated game, bundled with its
  product question law, its coordinatewise referee and the bound `val(Gⁿ) ≥ val(G)ⁿ`.

## Implementation notes

The question law is `PMF.ofFintype` of the product mass; it sums to one because the sum over
pairs of question vectors of a product over coordinates is the `n`th power of the sum over one
coordinate (`Finset.sum_pow'`). The value bound plays an optimal strategy of the original game
in every coordinate: its success probability factors in the same way, as the `n`th power of the
original success probability.

## References

* [T. Holenstein, *Parallel Repetition: Simplifications and the No-Signaling Case*
  (Definitions 2.2 and 2.3)][holenstein2009parallel]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.ParallelRepetitionWanted

open Cslib.Complexity.PCP
open scoped ENNReal

section Helpers

variable {X Y : Type*} [Fintype X] [Fintype Y]

-- Summing a product over coordinates on pairs of question vectors gives the `n`th power of the
-- sum over one coordinate.
private theorem sum_pairs_prod_eq_pow (n : ℕ) (g : X × Y → ℝ≥0∞) :
    ∑ q : (Fin n → X) × (Fin n → Y), ∏ j, g (q.1 j, q.2 j) = (∑ z, g z) ^ n := by
  rw [Finset.sum_pow', Fintype.piFinset_univ,
    ← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)).sum_comp]
  rfl

-- The product of a law on question pairs over the coordinates sums to one.
private theorem sum_pairs_prod_eq_one (n : ℕ) (μ : PMF (X × Y)) :
    ∑ q : (Fin n → X) × (Fin n → Y), ∏ j, μ (q.1 j, q.2 j) = 1 := by
  have h : ∑ z, μ z = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  rw [sum_pairs_prod_eq_pow, h, one_pow]

end Helpers

-- A game with the product question law and the coordinatewise referee gives a strategy of `G`,
-- played in every coordinate, the `n`th power of its success probability in `G`.
private theorem successProb_of_product {X Y A B : Type*} [Finite X] [Finite Y] [Finite A]
    [Finite B] (G : TwoProverGame X Y A B) (n : ℕ)
    (G' : TwoProverGame (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (hlaw : ∀ q : (Fin n → X) × (Fin n → Y),
      G'.questionLaw q = ∏ j, G.questionLaw (q.1 j, q.2 j))
    (hacc : ∀ xs ys as bs, G'.accept xs ys as bs = true ↔
      ∀ j, G.accept (xs j) (ys j) (as j) (bs j) = true)
    (σ : (X → A) × (Y → B)) :
    G'.successProb (fun xs j => σ.1 (xs j), fun ys j => σ.2 (ys j)) = G.successProb σ ^ n := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  simp only [TwoProverGame.successProb, Cslib.Crypto.Framework.winProb, PMF.map_apply,
    tsum_fintype]
  rw [← ENNReal.toReal_pow, ← sum_pairs_prod_eq_pow]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Fintype.prod_ite_zero, hlaw, eq_comm (a := true), hacc]
  congr

/-- **Parallel repetition of a two-prover game.** The $n$-fold _parallel repetition_ $G^{n}$
of a two-prover game $G = (X, Y, A, B, \mu, V)$ is the game with questions $X^n, Y^n$,
answers $A^n, B^n$, question distribution $\mu^{\otimes n}$ (independent coordinates) and
predicate $V^{n}(\vec x, \vec y, \vec a, \vec b) = \prod_{j=1}^n V(x_j, y_j, a_j, b_j)$.
Strategies of $G^n$ are arbitrary maps $X^n \to A^n$ and $Y^n \to B^n$, so one coordinate's
answer may depend on all questions. Playing an optimal strategy of $G$ independently in each
coordinate gives $\mathrm{val}(G^n) \ge \mathrm{val}(G)^n$. Here $X, Y, A, B$ are finite, and
$A, B$ are nonempty. In Lean this is the game with questions `Fin n → X` and `Fin n → Y`,
answers `Fin n → A` and `Fin n → B`, question law with independent coordinates, referee
predicate accepting exactly when every coordinate accepts, and value at least the $n$th power
of the original value, by `TwoProverGame.successProb` and `TwoProverGame.value`.

Sources: T. Holenstein, "Parallel Repetition: Simplifications and the No-Signaling Case",
Theory of Computing 5, 2009. R. Raz, "A Parallel Repetition Theorem",
SIAM Journal on Computing 27(3), 1998. -/
noncomputable def parallelRepetition {X Y A B : Type*} [Finite X] [Finite Y] [Finite A]
    [Finite B] [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B) (n : ℕ) :
    { G' : TwoProverGame (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) //
      (∀ q : (Fin n → X) × (Fin n → Y),
        G'.questionLaw q = ∏ j, G.questionLaw (q.1 j, q.2 j)) ∧
      (∀ xs ys as bs,
        (G'.accept xs ys as bs = true) ↔
          ∀ j, G.accept (xs j) (ys j) (as j) (bs j) = true) ∧
      G'.value ≥ G.value ^ n } :=
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  let G' : TwoProverGame (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) :=
    { questionLaw := PMF.ofFintype (fun q => ∏ j, G.questionLaw (q.1 j, q.2 j))
        (by exact sum_pairs_prod_eq_one n G.questionLaw)
      accept := fun xs ys as bs => decide (∀ j, G.accept (xs j) (ys j) (as j) (bs j) = true) }
  ⟨G', fun _ => rfl, fun _ _ _ _ => decide_eq_true_iff, by
    obtain ⟨⟨σ, hσ⟩, -⟩ := G.isGreatest_successProb
    rw [← hσ, ← successProb_of_product G n G' (fun _ => rfl) (fun _ _ _ _ => decide_eq_true_iff) σ]
    exact G'.isGreatest_successProb.2 (Set.mem_range_self _)⟩

end Cslib.ParallelRepetitionWanted
