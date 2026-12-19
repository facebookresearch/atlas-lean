# Angluin-Aspnes-Diamadi-Fischer-Peralta theorem: every Presburger-definable predicate is stably computable by a population protocol

Every Presburger-definable predicate of the input counts is stably computable by a population protocol of anonymous finite-state agents that interact in pairs under a fair scheduler.

Let population protocols, fair executions and stable computation be as in the population-protocol model: a finite state set $Q$, input alphabet $\Sigma$, pairwise transition function $\delta$ and output map $\omega$, with inputs $x\in\mathbb N^\Sigma$ of size $|x|\ge2$. Let $a_\sigma\in\mathbb Z$ for $\sigma\in\Sigma$, $c\in\mathbb Z$ and an integer modulus $m\ge 2$.

**Theorem (Angluin, Aspnes, Diamadi, Fischer and Peralta, 2006).** Under the hypotheses above, each threshold predicate and each remainder predicate is stably computable, the stably computable predicates are closed under negation, conjunction and disjunction, and therefore every predicate definable by a first-order formula of Presburger arithmetic $(\mathbb N,+,<,0,1)$ is stably computable:

$$
\Bigl[\textstyle\sum_{\sigma\in\Sigma}a_\sigma x_\sigma<c\Bigr]\quad\text{and}\quad\Bigl[\textstyle\sum_{\sigma\in\Sigma}a_\sigma x_\sigma\equiv c\pmod m\Bigr]\ \text{are stably computable}.
$$

The constructions use agents whose states store bounded counters; the number of states depends on the coefficients and modulus but not on the population size.

## Depends on

None.

## Proof depends on

- [Quantifier elimination for Presburger arithmetic](../../../../Logic/first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Population protocols and stable computation under global fairness.
2. Explicit protocols for threshold predicates (bounded accumulation of weighted counts) and for remainder predicates (summation modulo $m$).
3. Product construction proving closure under Boolean operations.
4. Presburger quantifier elimination reduces every definable predicate to Boolean combinations of thresholds and remainders.

## Sources

- [D. Angluin, J. Aspnes, Z. Diamadi, M. J. Fischer and R. Peralta, *Computation in networks of passively mobile finite-state sensors*, Distributed Computing 18(4) (2006), 235-253.](https://doi.org/10.1007/s00446-005-0138-3)
