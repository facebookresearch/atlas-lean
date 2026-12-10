/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashExistence
public import MathlibExt.GameTheory.ExpectedCostPolynomials

/-!
# Totally mixed Nash equilibrium

For finitely many players with finite nonempty action sets and real costs, a totally mixed Nash
profile is a mixed Nash equilibrium that gives every pure action of every player positive weight.
We use the existing simplex profiles and negate costs to use the payoff-maximizing Nash predicate.

## Main results

* `isTotallyMixedNash_iff_forall_cost_le_and_weights_pos`: no mixed deviation lowers a player's
  expected cost, and every weight is positive.
* `exists_isTotallyMixedNash_iff_costPolynomial_eq`: a vector of weights is a totally mixed Nash
  equilibrium exactly when its weights are positive, each player's weights sum to `1`, and each
  player's pure actions all have the same expected cost (`costPolynomial` evaluated at the
  weights).

## References

* Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
  28(3) (2003), 424–432; numbering of arXiv:math/0301001 (the version read), §2, the positivity
  condition accompanying equation (1).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MixedNashExistence

open Convexity

/-- **Totally mixed Nash equilibrium.** In a finite game with finite nonempty pure action sets
and real costs `c`, a profile `σ` of independent standard-simplex strategies is totally mixed
Nash if it is a mixed Nash equilibrium for the payoffs `-c` (no unilateral mixed deviation lowers
expected cost) and every player's weight on every pure action is strictly positive. A player
with only one action may give it weight `1`. See Datta (2003), §2, the positivity condition
accompanying equation (1). -/
def IsTotallyMixedNash {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (c : ι → (∀ j, A j) → ℝ)
    (σ : ∀ i, StdSimplex ℝ (A i)) : Prop :=
  IsMixedNash (fun i s => -c i s) σ ∧ ∀ i (a : A i), 0 < (σ i).weights a

/-- **Cost criterion for a totally mixed Nash equilibrium.** In a finite game with finite
nonempty pure action sets and real costs `c`, a profile `σ` of independent mixed strategies is
totally mixed Nash exactly when no unilateral mixed deviation lowers a player's expected cost
and every pure action of every player has positive weight. -/
theorem isTotallyMixedNash_iff_forall_cost_le_and_weights_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (c : ι → (∀ j, A j) → ℝ) (σ : ∀ i, StdSimplex ℝ (A i)) :
    IsTotallyMixedNash c σ ↔
      (∀ i (τ : StdSimplex ℝ (A i)),
        expectedPayoff c σ i ≤ expectedPayoff c (Function.update σ i τ) i) ∧
      ∀ i (a : A i), 0 < (σ i).weights a := by
  simp only [IsTotallyMixedNash, IsMixedNash, expectedPayoff_neg, neg_le_neg_iff]

open MvPolynomial in
/-- **Totally mixed Nash equilibria are the positive profiles with equal pure-strategy costs.**
In a finite game with finite nonempty pure action sets `A i` and real costs `c`, write
`C_i(x; a)` for the expected cost to player `i` of the pure action `a` when every other player
`j` plays the weights `x j`: the value of `costPolynomial c i (some a)` at `x`, that is,
`∑_{s : s i = a} c i s ∏_{j ≠ i} x j (s j)`. A vector of weights `x = (x i a)` is the profile of
weights of a totally mixed Nash equilibrium exactly when

1. `x i a > 0` for every player `i` and every action `a` of `i`,
2. `∑ₐ x i a = 1` for every player `i`, and
3. `C_i(x; a) = C_i(x; b)` for every player `i` and all actions `a`, `b` of `i`.

Source's version: the source works with payoffs rather than costs, states the equalities as
`u_i(s_ij, σ_{-i}) = u_i(s_i0, σ_{-i})` for each pure strategy `s_ij` against the first one `s_i0`,
for a profile `σ` of mixed strategies (so condition 2 holds), and requires `0 < σ_i(s_i) < 1`,
which excludes players with a single pure strategy; condition 1 here allows them, with weight `1`.

Source: Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
28(3) (2003), 424–432; numbering of arXiv:math/0301001 (the version read), §2, the condition for a
totally mixed Nash equilibrium with equation (1). -/
theorem exists_isTotallyMixedNash_iff_costPolynomial_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (c : ι → (∀ j, A j) → ℝ) (x : ∀ i, A i → ℝ) :
    (∃ σ : ∀ i, StdSimplex ℝ (A i), (∀ i a, (σ i).weights a = x i a) ∧ IsTotallyMixedNash c σ) ↔
      (∀ i a, 0 < x i a) ∧ (∀ i, ∑ a, x i a = 1) ∧
        ∀ i (a b : A i), eval (fun v => x v.1 v.2) (costPolynomial c i (some a)) =
          eval (fun v => x v.1 v.2) (costPolynomial c i (some b)) := by
  -- the pure-strategy costs at `σ` are the values of the deviation polynomials at its weights
  have hcost : ∀ (σ : ∀ i, StdSimplex ℝ (A i)), (∀ i a, (σ i).weights a = x i a) →
      ∀ i (a : A i), eval (fun v => x v.1 v.2) (costPolynomial c i (some a)) =
        pureExpectedPayoff c σ i a := by
    intro σ hσ i a
    have hx : (fun v : Σ j, A j => x v.1 v.2) = fun v => (σ v.1).weights v.2 :=
      funext fun v => (hσ v.1 v.2).symm
    rw [hx, eval_costPolynomial_some]
  constructor
  · rintro ⟨σ, hσ, hnash, hpos⟩
    refine ⟨fun i a => hσ i a ▸ hpos i a, fun i => ?_, fun i a b => ?_⟩
    · rw [← (σ i).total_of_fintype]
      exact Finset.sum_congr rfl fun a _ => (hσ i a).symm
    · -- every pure action is in the support, so all of them are best responses
      have hsupp := (isMixedNash_iff_support _ σ).1 hnash i
      have hab := hsupp a (hpos i a).ne' b
      have hba := hsupp b (hpos i b).ne' a
      rw [pureExpectedPayoff_neg, pureExpectedPayoff_neg, neg_le_neg_iff] at hab hba
      rw [hcost σ hσ, hcost σ hσ]
      exact le_antisymm hab hba
  · rintro ⟨hpos, hsum, heq⟩
    let σ : ∀ i, StdSimplex ℝ (A i) := fun i =>
      { weights := Finsupp.equivFunOnFinite.symm (x i)
        nonneg := fun a => by simpa using (hpos i a).le
        total := by
          rw [Finsupp.sum_fintype _ _ fun _ => rfl]
          simpa using hsum i }
    have hσ : ∀ i a, (σ i).weights a = x i a := fun i a => by simp [σ]
    refine ⟨σ, hσ, (isMixedNash_iff_support _ σ).2 fun i a _ b => ?_, fun i a => ?_⟩
    · rw [pureExpectedPayoff_neg, pureExpectedPayoff_neg, neg_le_neg_iff, ← hcost σ hσ,
        ← hcost σ hσ, heq i a b]
    · rw [hσ]
      exact hpos i a

end MathlibExt.GameTheory.MixedNashExistence
