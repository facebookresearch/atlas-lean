# Monotone recursion for a default set solves its system

Consider the [generalized fictitious default algorithm](generalized-fictitious-default-algorithm.md) for a model as in [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md), with $\sum_j C_{ij} < 1$ and $\lambda_i > 0$ for every bank $i$. The page assumes $\lambda_i > 0$ for every bank $i$.

**Theorem.** In Step 2 of the algorithm with default set $D_k$, the recursion that starts at $x^{(0)}_i = p^{(k)}_i$ ($i \in D_k$), $y^{(0)} = q^{(k)}$ and applies the right-hand sides of the system for $D_k$ is non-increasing, $(x^{(\nu + 1)}, y^{(\nu + 1)}) \le (x^{(\nu)}, y^{(\nu)})$, and its limit solves the system for $D_k$.

## Remarks

Weber and Weske (2017, proof of Theorem 3.5, step (i)) add: "Moreover, $(x, y)$ is the maximal solution to these equations by construction."

## Depends on

- [Generalized fictitious default algorithm](generalized-fictitious-default-algorithm.md): the system for a default set.
- [Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): the inverse demand function $f$ and $q_{\min}$.

## Proof depends on

- [Essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md): monotonicity of $w^*$.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: proof of Theorem 3.5, step (i), (9), (12) and the sentence after them (stated there for $\lambda \in [0, 1]^n$).
