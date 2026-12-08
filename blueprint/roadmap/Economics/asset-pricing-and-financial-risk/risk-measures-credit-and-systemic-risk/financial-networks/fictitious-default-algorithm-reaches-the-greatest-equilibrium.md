# Fictitious default algorithm reaches the greatest equilibrium

Consider the [generalized fictitious default algorithm](generalized-fictitious-default-algorithm.md) for a model as in [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md), with $\sum_j C_{ij} < 1$ and $\lambda_i > 0$ for every bank $i$. Let $(p^+, q^+)$ be the greatest price-payment equilibrium of [clearing with bankruptcy costs, fire sales and cross-holdings](clearing-with-bankruptcy-costs-fire-sales-and-cross-holdings.md).

**Theorem.**

1. In every update step, the system for the current default set has a greatest solution below the current pair, so the algorithm is well defined.
2. The pairs it produces are non-increasing, $(p^{(k+1)}, q^{(k+1)}) \le (p^{(k)}, q^{(k)})$, and dominate the greatest equilibrium, $(p^{(k)}, q^{(k)}) \ge (p^+, q^+)$.
3. The default sets are non-decreasing, $D_k \subseteq D_{k+1}$, and the algorithm stops after at most $n + 1$ updates, with output $(p^+, q^+)$.


## Depends on

- [Generalized fictitious default algorithm](generalized-fictitious-default-algorithm.md): the algorithm, the system for a default set and greatest solutions below a pair.
- [Clearing with bankruptcy costs, fire sales and cross-holdings](clearing-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): the greatest price-payment equilibrium.

## Proof depends on

- [Essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md): monotonicity of $w^*$ in payments and price.
- [Price-payment map is a monotone self-map](price-payment-map-is-a-monotone-self-map.md): $\Phi$ maps $[0, \bar p] \times [q_{\min}, q_0]$ into itself, so $(\bar p, q_0) \ge (p^+, q^+)$.
- [Recursion for a default set converges to the greatest solution below its start](recursion-for-a-default-set-converges-to-the-greatest-solution-below-its-start.md): the recursion for each default set is non-increasing and converges to a solution of the system for $D_k$, which dominates every solution below its starting pair.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: Theorem 3.5 and its proof in the section “Proofs”, steps (i)–(iii) (for $\lambda \in [0, 1]^n$; this page assumes $\lambda_i > 0$, since the formula for $\nu_i$ does not define it when $\lambda_i = 0$). The proof's reference to “Definition 3.1” is to the price-payment equilibrium of Definition 2.3.
