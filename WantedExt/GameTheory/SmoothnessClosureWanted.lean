/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.NoRegretDynamics

@[expose] public section

open MathlibExt.GameTheory.NoRegretDynamics

namespace MathlibExt.GameTheory.SmoothnessClosureWanted

/-- **Closure of smooth cost games.** For finitely many players sharing a strategy set,
nonnegative costs and nonnegative `λ`, smoothness is preserved by nonnegative scaling
(including zero), simultaneous composition with coordinatewise maximum parameters,
coordinatewise strategy restriction, pointwise sums with common parameters, and increasing
either parameter. In a simultaneous composition each player's strategy is a pair, and its
cost is the sum of the component costs on the projected profiles. Restriction uses the same
strategy predicate for every player. The sum clause is the diagonal restriction of the
composition of two games on the same strategy set. Strategy sets need not be finite, and
`μ` is an arbitrary real number.

Sources: T. Roughgarden, *Intrinsic Robustness of the Price of Anarchy*, J. ACM 62(5)
(2015), Definition 2.1; S. Merten, A. Bagnall and G. Stewart, *Verified Learning Without
Regret: From Algorithmic Game Theory to Distributed Systems with Mechanized Complexity
Guarantees*, ESOP 2018, LNCS 10801, pp. 561–588, §4, Definition 1, Fig. 4
(ScalarSmooth, ProductSmooth, SigmaSmooth and the diagonal combinator), and the subsequent
text on enlarging smoothness parameters. -/
theorem_wanted isSmooth_closure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Type*} {B : Type*} :
    (∀ (cost : ι → (ι → A) → ℝ) (lam mu : ℝ),
      (∀ i s, 0 ≤ cost i s) → 0 ≤ lam → IsSmooth cost lam mu →
      ∀ (α : ℝ), 0 ≤ α → IsSmooth (fun i s => α * cost i s) lam mu) ∧
    (∀ (costA : ι → (ι → A) → ℝ) (costB : ι → (ι → B) → ℝ)
      (lamA muA lamB muB : ℝ),
      (∀ i s, 0 ≤ costA i s) → (∀ i s, 0 ≤ costB i s) →
      0 ≤ lamA → 0 ≤ lamB → IsSmooth costA lamA muA → IsSmooth costB lamB muB →
      IsSmooth (fun i (s : ι → A × B) =>
        costA i (fun j => (s j).1) + costB i (fun j => (s j).2))
        (max lamA lamB) (max muA muB)) ∧
    (∀ (cost : ι → (ι → A) → ℝ) (lam mu : ℝ),
      (∀ i s, 0 ≤ cost i s) → 0 ≤ lam → IsSmooth cost lam mu →
      ∀ (p : A → Prop),
        IsSmooth (fun i (s : ι → {a : A // p a}) => cost i (fun j => (s j).val)) lam mu) ∧
    (∀ (cost cost' : ι → (ι → A) → ℝ) (lam mu : ℝ),
      (∀ i s, 0 ≤ cost i s) → (∀ i s, 0 ≤ cost' i s) →
      0 ≤ lam → IsSmooth cost lam mu → IsSmooth cost' lam mu →
      IsSmooth (fun i s => cost i s + cost' i s) lam mu) ∧
    (∀ (cost : ι → (ι → A) → ℝ) (lam mu lam' mu' : ℝ),
      (∀ i s, 0 ≤ cost i s) → 0 ≤ lam → IsSmooth cost lam mu →
      lam ≤ lam' → mu ≤ mu' → IsSmooth cost lam' mu')

end MathlibExt.GameTheory.SmoothnessClosureWanted
