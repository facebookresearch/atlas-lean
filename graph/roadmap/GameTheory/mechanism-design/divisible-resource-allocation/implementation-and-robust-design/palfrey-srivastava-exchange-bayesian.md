# Bayesian implementation in exchange economies

Palfrey and Srivastava showed that incentive compatibility and Bayesian monotonicity are necessary for Bayesian implementation and that, in pure exchange economies with at least three traders, these two conditions are also sufficient.

**Setting.** There are $n$ agents and $\ell\ge 1$ private goods with a fixed aggregate endowment $\omega\in\mathbb{R}^\ell_{++}$. Outcomes are feasible allocations

$$
a=(a_1,\dots,a_n),\qquad a_i\in\mathbb{R}^\ell_+,\qquad \sum_{i=1}^n a_i\le\omega .
$$

Agent $i$ has a finite type set $T_i$, types have a common prior $q$ with $q(t)>0$ for every $t\in T=T_1\times\dots\times T_n$, and agent $i$ has a utility $u_i(a_i,t)$ that depends on its own bundle, is continuous, and is strictly increasing in $a_i$. Interim utilities, deceptions, incentive compatibility and Bayesian implementation are as in [Bayesian monotonicity](bayesian-monotonicity.md) and [Jackson's characterization](jackson-bayesian-implementation.md).

**Theorem (Palfrey and Srivastava 1989).** (a) For any $n\ge 2$, every Bayesian implementable social choice set satisfies incentive compatibility and Bayesian monotonicity. (b) In an exchange economy as above with $n\ge 3$, every social choice set satisfying incentive compatibility and Bayesian monotonicity is Bayesian implementable.

**Remark.** Because $q$ has full support on a product set, the only common-knowledge partition is trivial, so closure holds automatically; strict monotonicity in own consumption makes the environment economic, since for every agent the whole endowment is a fixed outcome that is never worse than her bundle in an allocation, and at any allocation it is better for every agent but at most one.

## Depends on

- [Bayesian monotonicity](bayesian-monotonicity.md)
- [Jackson characterization of Bayesian implementation](jackson-bayesian-implementation.md)

## Proof depends on

None.

## Expansion

- Necessity of incentive compatibility follows from the revelation principle, and necessity of Bayesian monotonicity from the failure of a deceived equilibrium to remain an equilibrium.
- For sufficiency, build an augmented revelation mechanism: consistent reports produce the reported allocation rule, a lone deviator chooses among test rules supplied by Bayesian monotonicity, and wider disagreement awards the whole endowment to the winner of an integer game.
- Strictly increasing utilities ensure the integer game has no equilibrium, since every losing agent wants to win it, leaving only equilibria that implement elements of the social choice set.

## Sources

- [Palfrey and Srivastava, Implementation with Incomplete Information in Exchange Economies, Econometrica 57 (1989)](https://doi.org/10.2307/1912575)
