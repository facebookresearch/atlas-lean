# Greatest re-evaluated equity

Consider a payment system $(L, b)$ with total obligations $\bar L$ and total claims $\bar A$, and a valuation function $\mathbb{V}$ with parameter $k \ge 0$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md). Let $\mathcal{D} = [b - \bar L, b + \bar A - \bar L]$ $\subseteq \mathbb{R}^N$ be the order interval for the componentwise order, and let $\Phi : \mathcal{D} \to \mathbb{R}^N$ be the re-evaluation map,

$$
\Phi_i(E) = b_i + \sum_{j : \bar L_j > 0} L_{ji} \, \mathbb{V}((E_j + \bar L_j)/\bar L_j) - \bar L_i .
$$

**Theorem.** The re-evaluated equities of $(L, b)$, the fixed points of $\Phi$ in $\mathcal{D}$, include a greatest one $E^*$; and if $\Phi' \ge \Phi$ pointwise on $\mathcal{D}$ for another monotone self-map $\Phi'$ of $\mathcal{D}$, then the greatest fixed point of $\Phi'$ is at least $E^*$. The same holds for the compressed system $(L^{\mathcal{C}, \mu}, b^{\mathcal{C}, \mu, \gamma})$ on its own order interval.

*Embedding into a complete lattice.* The proof applies the Knaster–Tarski theorem to $\Phi$ on $\mathcal{D}$, which needs three facts, each checked directly.

1. $\mathcal{D}$ is a complete lattice: it is the product of the closed intervals $[b_i - \bar L_i, b_i + \bar A_i - \bar L_i]$, every subset of which has a supremum and an infimum in the interval, taken coordinatewise.
2. $\Phi$ maps $\mathcal{D}$ into itself: since $0 \le \mathbb{V} \le 1$ and $\sum_{j : \bar L_j > 0} L_{ji} \le \sum_j L_{ji} = \bar A_i$, each $\Phi_i(E)$ lies between $b_i - \bar L_i$ and $b_i + \bar A_i - \bar L_i$.
3. $\Phi$ is monotone: if $E \le E'$ then $(E_j + \bar L_j)/\bar L_j \le (E'_j + \bar L_j)/\bar L_j$ for every $j$ with $\bar L_j > 0$, $\mathbb{V}$ is non-decreasing (its $r$ is non-decreasing and $r \le 1$), and $L_{ji} \ge 0$, so $\Phi(E) \le \Phi(E')$.

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): payment systems, valuation functions and re-evaluated equity.

## Proof depends on

- Facts 1–3 are the checks given on the page.
- [The greatest fixed point of a monotone map on a complete lattice](../../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md): applied to $\Phi$ on the complete lattice $\mathcal{D}$ of fact 1, a monotone self-map by facts 2 and 3, gives $E^* = \operatorname{gfp} \Phi$.
- [Greatest fixed point of a monotone map](../../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md): the monotonicity of $f \mapsto \operatorname{gfp} f$ gives the comparison for $\Phi \le \Phi'$.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 3.2 (Definition 3.6 with the order intervals in (12) and (14), and the existence statement after (15), which refers to Veraart (2020, Theorem 2.5)).
