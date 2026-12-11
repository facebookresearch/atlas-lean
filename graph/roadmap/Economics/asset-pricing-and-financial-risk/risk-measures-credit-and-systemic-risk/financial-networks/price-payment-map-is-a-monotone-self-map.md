# Price-payment map is a monotone self-map

Consider the setting of [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md), with $\sum_j C_{ij} < 1$ and $\lambda_i > 0$ for every bank $i$, and with $w^*(p, q)$ the unique essential net worths vector of [essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md). Let $\mathcal{D} = [0, \bar p] \times [q_{\min}, q_0]$, ordered componentwise, and $\Phi(p, q) = \big( \chi(p, q), f(\theta(p, q)) \big)$ for $(p, q) \in \mathcal{D}$, so that the price-payment equilibria are the fixed points of $\Phi$ in $\mathcal{D}$. The page assumes $\lambda_i > 0$ for every bank $i$.

**Theorem.**

1. $\Phi$ maps $\mathcal{D}$ into itself.
2. $\Phi$ is monotone: if $(p^1, q^1) \le (p^2, q^2)$ in $\mathcal{D}$, then $\Phi(p^1, q^1) \le \Phi(p^2, q^2)$.


## Remarks

Weber and Weske (2017, Lemma 3.1) state, for $\lambda \in [0, 1]^n$: "The function $\Phi$ has the following properties: (a) $\Phi$ is bounded: For all $(p, q) \in [0, \bar p] \times [q_{\min}, q_0]$: $\Phi(p, q) \ge (0, q_{\min})$ and $\Phi(p, q) \le (\bar p, q_0)$, (b) $\Phi$ is monotone: For $(p_1, q_1) \le (p_2, q_2)$: $\Phi(p_1, q_1) \le \Phi(p_2, q_2)$."

## Depends on

- [Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): $\chi$, $\eta$, $\theta$, $f$ and price-payment equilibria.
- [Essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md): the essential net worths vector and its monotonicity.

## Proof depends on

- Essential net worths exist, are unique and are monotone, linked under Depends on: part 2.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: Lemma 3.1 and its proof in the section “Proofs” (stated there for $\lambda \in [0, 1]^n$).
