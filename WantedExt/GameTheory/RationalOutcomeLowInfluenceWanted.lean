/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fintype.Perm

/-!
# Probability of a rational outcome for low-influence rules

Each of `n` voters ranks three alternatives, independently and uniformly at random among the six
strict rankings, and the same rule `f : {-1, 1}ⁿ → {-1, 1}` decides each of the three pairwise
contests. This file states the bound of Mossel, O'Donnell and Oleszkiewicz: when `f` is odd and
all its influences are small enough, the outcome is rational (the three pairwise outcomes are not
cyclic) with probability at most `3/4 + (3/(2π)) arcsin (1/3) + ε`.

The rule is a real-valued function on `BooleanCube.BoolCube n` taking the values `1` and `-1`,
and its influences are `BooleanCube.boolInfluence`; for such a rule, the influence of a coordinate
is the probability that negating it changes the value
(`BooleanCube.boolInfluence_eq_expect_ite_ne`). A ranking is a permutation of `Fin 3` sending each
alternative to its position, and the probability is the uniform average over all profiles of
rankings, as in Kalai's formula `BooleanCube.probability_condorcet_winner_eq_noiseStab`.

## References

* E. Mossel, R. O'Donnell and K. Oleszkiewicz, *Noise stability of functions with low influences:
  invariance and optimality*, Annals of Mathematics 171(1) (2010), 295–341, Theorem 2.9.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Section 11.7.
-/

@[expose] public section

namespace BooleanCube

open scoped BigOperators

/-- **Probability of a rational outcome for low-influence rules.** Number the three alternatives
$a, b, c$ as $0, 1, 2$. A profile of $n$ voters gives each voter $i$ one of the six strict rankings
of the alternatives, written as the permutation $\sigma_i$ of $\{0, 1, 2\}$ that sends each
alternative to its position, position $0$ being the top, so that voter $i$ prefers $u$ to $w$
exactly when $\sigma_i(u) < \sigma_i(w)$. A point $x$ of $\{-1, 1\}^n$ is a function from
$\{0, \dots, n - 1\}$ to the Booleans, true standing for $1$ and false for $-1$, and $-x$ negates
every coordinate of $x$. For a pair $(u, w)$ of alternatives, $v_{uw} \in \{-1, 1\}^n$ has $i$-th
coordinate $1$ if voter $i$ prefers $u$ to $w$, and $-1$ otherwise. A rule
$f : \{-1, 1\}^n \to \mathbb{R}$ taking only the values $1$ and $-1$ decides the pairs $(a, b)$,
$(b, c)$ and $(c, a)$: $f(v_{uw}) = 1$ means that $u$ is socially preferred to $w$, and
$f(v_{uw}) = -1$ that $w$ is preferred to $u$. The outcome is rational when these three social
preferences are not cyclic, that is, when $f(v_{ab})$, $f(v_{bc})$ and $f(v_{ca})$ are not all
equal (all equal to $1$ is the cycle $a \succ b \succ c \succ a$, and all equal to $-1$ the cycle
$a \succ c \succ b \succ a$).

Then for every $\varepsilon > 0$ there is $\tau > 0$ such that for every $n \ge 1$ and every such
rule $f$ that is odd, $f(-x) = -f(x)$ for all $x$, and has $\mathrm{Inf}_i[f] \le \tau$ for every
voter $i$, the probability of a rational outcome when the voters choose their rankings
independently and uniformly at random, that is, the average over all $6^n$ profiles of the
indicator of a rational outcome, is at most
$\frac34 + \frac{3}{2\pi} \arcsin\frac13 + \varepsilon$. Here
$\mathrm{Inf}_i[f] = \mathbb{E}_x\big[\big((f(x) - f(x^{\oplus i})) / 2\big)^2\big]$ is the
influence of voter $i$ on $f$, the expectation being over $x$ uniform on $\{-1, 1\}^n$, and
$x^{\oplus i}$ is $x$ with its $i$-th coordinate negated.

Source:
- E. Mossel, R. O'Donnell and K. Oleszkiewicz, "Noise stability of functions with low
  influences: invariance and optimality", *Annals of Mathematics* 171(1) (2010), 295–341,
  <https://annals.math.princeton.edu/2010/171-1/p05>; extended abstract in *Proceedings of the
  46th Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2005), 21–30.
  Theorem 2.9, with Kalai's identity recalled in Section 2.3.1.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014; author's
  corrected electronic edition with unchanged numbering, <https://arxiv.org/abs/2105.10386>.
  Theorem 2.56, the Majority Is Stablest Theorem, and the closing paragraph of Section 11.7,
  which combines them through (11.38). -/
public theorem_wanted probability_rational_outcome_le_of_low_influence {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ n : ℕ, 1 ≤ n → ∀ f : BoolCube n → ℝ, (∀ x, f x = 1 ∨ f x = -1) →
      (∀ x, f (fun i => !x i) = -f x) → (∀ i, boolInfluence f i ≤ τ) →
        (𝔼 σ : Fin n → Equiv.Perm (Fin 3),
          let ab := f fun i => decide (σ i 0 < σ i 1)
          let bc := f fun i => decide (σ i 1 < σ i 2)
          let ca := f fun i => decide (σ i 2 < σ i 0)
          if ¬ (ab = bc ∧ bc = ca) then (1 : ℝ) else 0) ≤
          3 / 4 + 3 / (2 * Real.pi) * Real.arcsin (1 / 3) + ε

end BooleanCube
