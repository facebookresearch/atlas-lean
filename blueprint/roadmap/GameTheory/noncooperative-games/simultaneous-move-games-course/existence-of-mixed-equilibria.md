# Week 7: Existence of mixed equilibria, and what it does not give

Matching pennies has no pure equilibrium. Nash's theorem says that once players may randomize, every finite game has an equilibrium. This unit proves it from a fixed-point theorem and then marks its limits: existence says nothing about uniqueness, about finding an equilibrium quickly, or about games with an empty action set.

## Learning objectives

After this unit you can:

1. state Nash's theorem with its exact hypotheses: finitely many players, each with a finite nonempty action set;
2. state Brouwer's fixed-point theorem for nonempty compact convex subsets of a finite-dimensional real space, and check its hypotheses for the set of mixed profiles;
3. reproduce Nash's gain map and prove that its fixed points are exactly the mixed equilibria;
4. separate four claims that are easily confused: existence, uniqueness, efficient computation, and the difference between product-form equilibria and correlated distributions.

## Prerequisites

- Week 6: the support condition and pure deviations.
- Continuity of finite sums, products and of $\max(0, \cdot)$; compactness and convexity of simplices.

## Lesson

### The theorem

**Theorem (Nash).** Every game with finitely many players, each with a finite nonempty set of actions and real utilities, has a mixed Nash equilibrium.

**Brouwer's theorem.** If $K$ is a nonempty compact convex subset of a finite-dimensional real normed space and $f : K \to K$ is continuous, then $f$ has a fixed point.

The set of mixed profiles $K = \prod_i \Delta(A_i)$, viewed inside $\prod_i \mathbb{R}^{A_i}$, is compact (a closed and bounded subset of the finite-dimensional space $\prod_i \mathbb{R}^{A_i}$), convex (a product of convex sets), and nonempty because each $A_i$ is nonempty (week 5, C2).

### Nash's gain map

For a mixed profile $\sigma$, player $i$ and action $a$, define the **gain** $g_{i,a}(\sigma) = \max\big(0,\ U_i(a, \sigma_{-i}) - U_i(\sigma)\big)$, and

$$f(\sigma)_i(a) = \frac{\sigma_i(a) + g_{i,a}(\sigma)}{1 + \sum_{b \in A_i} g_{i,b}(\sigma)}.$$

- $f(\sigma)_i$ is a probability vector: entries are nonnegative and the numerators sum to the denominator.
- $f$ is continuous: expected payoffs are polynomials in the entries of $\sigma$, and the denominator is at least 1.

So Brouwer gives $\sigma$ with $f(\sigma) = \sigma$.

**Fixed points are equilibria.** Fix $i$. Since $U_i(\sigma) = \sum_a \sigma_i(a) U_i(a, \sigma_{-i})$ is an average over the support, some $a$ with $\sigma_i(a) > 0$ has $U_i(a, \sigma_{-i}) \le U_i(\sigma)$, so $g_{i,a}(\sigma) = 0$. The fixed-point equation at this $a$ reads $\sigma_i(a) = \sigma_i(a) / (1 + \sum_b g_{i,b}(\sigma))$, and since $\sigma_i(a) > 0$ the denominator is 1: every gain of player $i$ is 0. That is, $U_i(b, \sigma_{-i}) \le U_i(\sigma)$ for every $b$, and by pure deviations (week 6) $\sigma$ is an equilibrium. Conversely, at an equilibrium all gains vanish and $f(\sigma) = \sigma$. ∎ (Nash 1951, pp. 286–288.)

### What existence does not say

- **Not uniqueness.** The coordination game of week 6 has three equilibria; a constant game has a continuum (exercise B2).
- **Not a fast algorithm.** The proof locates no fixed point and gives no bound on the work needed to find one. Week 11 gives a finite (exponential) search for two players, and week 14 explains why polynomial time is a research question.
- **Not without nonempty actions.** With an empty action set there are no mixed strategies at all (exercise C1).
- **Product form.** The equilibrium is a profile of independent mixtures. A correlated distribution on profiles, as in week 8, is a different object, and the theorem says nothing about it directly.

## Worked example: matching pennies

Row gets 1 when the actions match and −1 otherwise; column gets the opposite. Let $p = \Pr(\text{row H})$, $q = \Pr(\text{column H})$.
Row: $U(H) = q - (1 - q) = 2q - 1$, $U(T) = 1 - 2q$. Column: $U(H) = -p + (1 - p) = 1 - 2p$, $U(T) = 2p - 1$.

- If $q > \tfrac12$, row's unique best reply is H, so $p = 1$; then column's best reply is T, so $q = 0$, a contradiction. If $q < \tfrac12$, then $p = 0$, column plays H, $q = 1$, a contradiction. So $q = \tfrac12$.
- Similarly, if $p > \tfrac12$ then column's unique best reply is T (it earns $2p - 1 > 0 > 1 - 2p$), forcing $q = 0$; if $p < \tfrac12$ then column's unique best reply is H, forcing $q = 1$. Both contradict $q = \tfrac12$, so $p = \tfrac12$.
- At $p = q = \tfrac12$ both players are indifferent, so it is an equilibrium (support condition).

So matching pennies has exactly one equilibrium: both players mix half-half, with expected payoff 0 each. It has no pure equilibrium (week 1, C2).

## Exercises

**A1.** Compute Nash's gain map $f$ at the matching-pennies profile $p = 1$, $q = \tfrac12$, and confirm it is not a fixed point.

**A2.** Check that $f$ maps the equilibrium $p = q = \tfrac12$ to itself.

**B1.** For the coordination game of week 6, list all equilibria, and say which existence does and does not tell you about them.

**B2.** A 2 × 2 game in which row's utility is the constant $a$ and column's is the constant $b$. Show that every pair of mixed strategies is an equilibrium.

**C1.** Show that if some player has an empty action set, the game has no mixed profile, so the hypothesis "nonempty" in Nash's theorem cannot be dropped.

**C2.** Show that the map $\sigma \mapsto$ (some best reply to $\sigma$) cannot simply replace $f$ in the proof: give a game where no *continuous* selection of best replies exists.

## Solutions

**A1.** $p = 1$ (row plays H), $q = \tfrac12$. Row: $U(H) = U(T) = 0$, $U(\sigma) = 0$; both row gains are 0, so row's part is unchanged. Column: against $p = 1$, column's H earns $1 - 2p = -1$ and T earns $2p - 1 = 1$; $U_2(\sigma) = \tfrac12(-1) + \tfrac12(1) = 0$. Gains: $g_H = 0$, $g_T = 1$. New column mixture: $\Pr(H) = (\tfrac12 + 0)/(1 + 1) = \tfrac14$ and $\Pr(T) = (\tfrac12 + 1)/2 = \tfrac34$. Since $\tfrac14 \ne \tfrac12$, it is not a fixed point.

**A2.** At $p = q = \tfrac12$ every pure action earns 0 and every expected payoff is 0, so all gains are 0 and $f(\sigma) = \sigma$.

**B1.** (T, L), (B, R) and $(\Pr(T), \Pr(L)) = (\tfrac23, \tfrac13)$, by week 6 including exercise B3. Existence guarantees at least one; it says nothing about there being three, about which is reached, or how to find them.

**B2.** Every pure action of row earns $a$ against any column mixture, so every row action attains the maximum and the support condition holds for any row mixture; likewise for the column with $b$. So the whole square $[0, 1]^2$ of $(\Pr(T), \Pr(L))$ is the equilibrium set.

**C1.** A mixed strategy on the empty set would satisfy $\sum_{a \in \emptyset} \sigma(a) = 1$, but the empty sum is 0. So that player has no mixed strategy, no mixed profile exists, and there is no equilibrium.

**C2.** Matching pennies: row's best reply is H for $q > \tfrac12$ and T for $q < \tfrac12$. Any best-reply selection as a function of $q$ jumps from T to H at $q = \tfrac12$ (it must be $\delta_T$ below and $\delta_H$ above), so it is discontinuous. Nash's gain map is continuous because it moves weight toward better actions gradually instead of jumping to a best reply.

## Sources

- John Nash, "Non-Cooperative Games", *Annals of Mathematics* 54 (1951), pp. 286–288 (the gain map and the fixed-point argument).
- Osborne and Rubinstein (1994), §3.1, Proposition 33.1 (existence of mixed equilibrium in finite games).

## Library pointers

- [Nash's theorem](../nash-s-theorem/README.md) and its statement page [every finite game with nonempty actions has a mixed Nash equilibrium](../nash-s-theorem/exists-is-mixed-nash.md); [mixed Nash equilibrium](../nash-s-theorem/is-mixed-nash.md).
- [Matching pennies has no pure Nash equilibrium](../nash-s-theorem/matching-pennies-has-no-pure-nash-equilibrium.md) and [classification of Nash equilibria of 2 × 2 games](../bimatrix-games-and-the-lemke-howson-algorithm/equilibria-of-two-by-two-games.md).
- Lean names: `MathlibExt.GameTheory.MixedNashExistence.exists_isMixedNash` (the unconditional theorem), [`MathlibExt.GameTheory.MixedNashExistence.exists_isMixedNash_of_brouwer`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/MixedNashExistence.lean#L467) (the same conclusion from a Brouwer hypothesis on the set of mixed profiles), [`MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/Analysis/Convex/BrouwerFixedPoint.lean#L468) (Brouwer's theorem), `MathlibExt.GameTheory.matchingPennies_no_pure_nash_unique_mixed_nash` (no pure equilibrium; the half-half profile is the unique mixed one), and [`MathlibExt.GameTheory.TwoByTwo.isBimatrixNash_const`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/TwoByTwo.lean#L195) (every pair is an equilibrium of a constant 2 × 2 game).

- [`matchingPennies_no_pure_nash_unique_mixed_nash`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/MatchingPennies.lean#L168), [`const_not_unique_isMixedNash`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/ExistenceNotUniqueness.lean#L72), [`stdSimplex_empty_isEmpty`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExtTest/GameTheory/StrategicFormExercises/ExistenceNotUniqueness.lean#L82).
