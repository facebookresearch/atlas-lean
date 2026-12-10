# Greatest re-evaluated equity

Consider a payment system $(L, b)$ with total obligations $\bar L$ and total claims $\bar A$, and a valuation function $\mathbb{V}$ with parameter $k \ge 0$, as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md). Let $\mathcal{D} = [b - \bar L, b + \bar A - \bar L]$ $\subseteq \mathbb{R}^N$ be the order interval for the componentwise order, and let $\Phi : \mathcal{D} \to \mathbb{R}^N$ be the re-evaluation map,

$$
\Phi_i(E) = b_i + \sum_{j : \bar L_j > 0} L_{ji} \, \mathbb{V}((E_j + \bar L_j)/\bar L_j) - \bar L_i .
$$

**Theorem.** The re-evaluated equities of $(L, b)$, the fixed points of $\Phi$ in $\mathcal{D}$, include a greatest one $E^*$; and if $\Phi' \ge \Phi$ pointwise on $\mathcal{D}$ for another monotone self-map $\Phi'$ of $\mathcal{D}$, then the greatest fixed point of $\Phi'$ is at least $E^*$. The same holds for the compressed system $(L^{\mathcal{C}, \mu}, b^{\mathcal{C}, \mu, \gamma})$ on its own order interval.


## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): payment systems, valuation functions and re-evaluated equity.

## Proof depends on

- [The greatest fixed point of a monotone map on a complete lattice](../../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md): applied to $\Phi$ on the complete lattice $\mathcal{D}$ (Veraart 2022, Definition 3.6 and proof of Lemma B.3), gives $E^* = \operatorname{gfp} \Phi$.
- [Greatest fixed point of a monotone map](../../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md): the monotonicity of $f \mapsto \operatorname{gfp} f$ gives the comparison for $\Phi \le \Phi'$.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 3.2 (Definition 3.6 with the order intervals in (12) and (14), and the existence statement after (15), which refers to Veraart (2020, Theorem 2.5)).
