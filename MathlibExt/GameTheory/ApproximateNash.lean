/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.GameTheory.MixedNashSupport

/-!
# Additive approximate Nash equilibrium

In a finite game with real costs, a mixed profile is an additive `ε`-approximate Nash
equilibrium if `0 ≤ ε` and no player can lower its expected cost by more than `ε` by
switching unilaterally to a pure action. In a finite bimatrix game with real payoffs,
the same bound applies to the payoff *increase* of either player, changing only its
own strategy to a pure one. The tolerance is in the units of the costs or payoffs;
there is no normalization or bound on matrix entries. At `ε = 0` these predicates
are equivalent to exact Nash equilibrium, with costs negated in the first case.

## References

* Christos H. Papadimitriou, *The Complexity of Finding Nash Equilibria*, in
  *Algorithmic Game Theory*, Cambridge University Press (2007), pp. 29–51,
  Section 2.6.6, p. 45 (additive payoff improvement).
* Michael Kearns, *Graphical Games*, in *Algorithmic Game Theory*, Cambridge
  University Press (2007), pp. 159–180, Section 7.2, p. 162 (additive approximation
  for binary actions and normalized payoffs). Here costs may be arbitrary reals,
  actions may be arbitrary finite types, and only pure deviations need to be checked
  since a mixed deviation gives a weighted average of pure-deviation costs.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open Convexity
open MixedNashExistence (expectedPayoff pureExpectedPayoff IsMixedNash
  isMixedNash_iff_forall_pureExpectedPayoff_le)
open LemkeHowsonWanted (bilinPayoff IsBimatrixNash)

/-- **Additive approximate Nash equilibrium for costs.** For finitely many players with
finite action sets and real costs `c`, an independent mixed profile `σ` is an additive
`ε`-approximate Nash equilibrium if `0 ≤ ε` and $E_i(\sigma) \le C_i(\sigma; a) + \varepsilon$
for every player `i` and every pure action `a` of that player. Here `E_i` is the expected
cost at `σ` and `C_i` is the expected cost when only `i` switches to the point mass at `a`.
With no players only `0 ≤ ε` remains; a player with no actions precludes a mixed profile.
This is the cost-minimizing pure-deviation form of Michael Kearns, *Graphical Games*,
Section 7.2, p. 162, without the binary-action or payoff normalization conventions. -/
def IsAdditiveApproxNashCost {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (ε : ℝ) (c : ι → (∀ i, S i) → ℝ)
    (σ : ∀ i, StdSimplex ℝ (S i)) : Prop :=
  0 ≤ ε ∧ ∀ i (a : S i), expectedPayoff c σ i ≤ pureExpectedPayoff c σ i a + ε

/-- **Zero tolerance for costs.** In a finite real-cost game, a mixed profile is a
zero-additive-approximate equilibrium if and only if it is a mixed Nash equilibrium
for the payoff game obtained by negating every cost. -/
theorem isAdditiveApproxNashCost_zero_iff_isMixedNash {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] (c : ι → (∀ i, S i) → ℝ)
    (σ : ∀ i, StdSimplex ℝ (S i)) :
    IsAdditiveApproxNashCost 0 c σ ↔ IsMixedNash (fun i s => -c i s) σ := by
  simp only [IsAdditiveApproxNashCost, le_refl, true_and, add_zero,
    isMixedNash_iff_forall_pureExpectedPayoff_le, pureExpectedPayoff, expectedPayoff,
    mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]

section Bimatrix

variable {M N : Type*} [Fintype M] [Fintype N]

/-- **Additive approximate Nash equilibrium of a bimatrix game.** Let `A` and `B` be
real payoff matrices on finite row and column sets `M` and `N`. The mixed pair `(x, y)`
is an additive `ε`-approximate Nash equilibrium if `0 ≤ ε`, every pure row deviation has
payoff at most `xᵀAy + ε` for the row player, and every pure column deviation has payoff
at most `xᵀBy + ε` for the column player. Both players maximize; the two inequalities use
`A` and `B` respectively, and the opponent's strategy is unchanged. No mixed pair exists
if either strategy set is empty. This is the bimatrix pure-deviation form of Christos H.
Papadimitriou, *The Complexity of Finding Nash Equilibria*, Section 2.6.6, p. 45. -/
def IsAdditiveApproxBimatrixNash (ε : ℝ) (A B : M → N → ℝ)
    (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) : Prop :=
  0 ≤ ε ∧ (∀ i, bilinPayoff A (StdSimplex.single i) y ≤ bilinPayoff A x y + ε) ∧
    ∀ j, bilinPayoff B x (StdSimplex.single j) ≤ bilinPayoff B x y + ε

/-- **Zero tolerance for bimatrix payoffs.** For real payoff matrices `A` and `B` on
finite row and column sets, a mixed pair satisfies the additive criterion at `ε = 0`
if and only if it is a bimatrix Nash equilibrium against all mixed unilateral deviations. -/
theorem isAdditiveApproxBimatrixNash_zero_iff_isBimatrixNash (A B : M → N → ℝ)
    (x : StdSimplex ℝ M) (y : StdSimplex ℝ N) :
    IsAdditiveApproxBimatrixNash 0 A B x y ↔ IsBimatrixNash A B x y := by
  classical
  simp only [IsAdditiveApproxBimatrixNash, le_refl, true_and, add_zero, IsBimatrixNash]
  constructor
  · rintro ⟨hrow, hcol⟩
    refine ⟨fun x' => ?_, fun y' => ?_⟩
    · calc
        bilinPayoff A x' y = ∑ i, x'.weights i * ∑ j, A i j * y.weights j := by
          simp only [bilinPayoff, Finset.mul_sum, mul_assoc]
        _ ≤ ∑ i, x'.weights i * bilinPayoff A x y := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (x'.nonneg i)
          simpa [bilinPayoff, Finsupp.single_apply, ite_mul] using hrow i
        _ = bilinPayoff A x y := by rw [← Finset.sum_mul, x'.total_of_fintype, one_mul]
    · calc
        bilinPayoff B x y' = ∑ j, (∑ i, x.weights i * B i j) * y'.weights j := by
          rw [bilinPayoff, Finset.sum_comm]
          simp only [Finset.sum_mul]
        _ ≤ ∑ j, bilinPayoff B x y * y'.weights j := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (y'.nonneg j)
          simpa [bilinPayoff, Finsupp.single_apply, mul_ite] using hcol j
        _ = bilinPayoff B x y := by rw [← Finset.mul_sum, y'.total_of_fintype, mul_one]
  · exact fun ⟨hrow, hcol⟩ => ⟨fun i => hrow (StdSimplex.single i),
      fun j => hcol (StdSimplex.single j)⟩

end Bimatrix

end MathlibExt.GameTheory
