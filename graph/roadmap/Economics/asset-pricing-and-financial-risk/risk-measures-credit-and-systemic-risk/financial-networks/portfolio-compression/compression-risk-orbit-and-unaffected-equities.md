# Compression risk orbit and unaffected equities

Let $N$ be the node set of a [payment network with portfolio compression](portfolio-compression-in-a-payment-network.md), with a liabilities matrix $X$ with zero diagonal, a conservative compression cycle $\mathcal C$ with node set $\mathcal C_{\mathrm{nodes}}$, maximal capacity $\mu_{\max}$ and $0<\mu\le\mu_{\max}$, payment obligations $L=VX$, initial margins $JX$, liquidity buffers $b$, $\gamma\in[0,1]$, and a valuation function $\mathbb V$ with parameter $k$. Write $\bar L$ and $\bar L^{\mathcal C,\mu}$ for the total obligations before and after compression, and $E^*$ and $E^{\mathcal C,\mu;\gamma;*}$ for the respective [greatest re-evaluated equities](greatest-re-evaluated-equity.md).

Let $\widehat G$ be the directed graph on $N$ with an edge from $i$ to $j$ exactly when $L_{ij}>0$. Define the compression risk orbit by

$$
\mathcal O=\mathcal C_{\mathrm{nodes}}\cup
\{j\in N:\text{there exist }i\in\mathcal C_{\mathrm{nodes}}
\text{ and a directed path from }i\text{ to }j\text{ in }\widehat G\}.
$$

For every $i\in N\setminus\mathcal O$,

$$
E_i^*=E_i^{\mathcal C,\mu;\gamma;*}.
$$

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md)
- [Greatest re-evaluated equity](greatest-re-evaluated-equity.md)

## Proof depends on

- [Nodes whose obligations compression removes](nodes-whose-obligations-compression-removes.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Expansion

- Prove that the greatest re-evaluated equities of the nodes outside $\mathcal O$ depend only on the restriction of the system to $N\setminus\mathcal O$ (Veraart, 2022, Appendix B, proof of Proposition 4.2).

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 4.1, Definition 4.1, Equation (24), Proposition 4.2; Appendix B, proof of Proposition 4.2, Equations (B.12)–(B.13).
