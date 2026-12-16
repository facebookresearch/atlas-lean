# Necessary conditions for compression to be harmful

Let $N$ be the node set of a [payment network with portfolio compression](portfolio-compression-in-a-payment-network.md), with a liabilities matrix $X$ with zero diagonal, a conservative compression cycle $\mathcal C$ with node set $\mathcal C_{\mathrm{nodes}}$, maximal capacity $\mu_{\max}$ and $0<\mu\le\mu_{\max}$, payment obligations $L=VX$, initial margins $JX$, liquidity buffers $b$, $\gamma\in[0,1]$, and a valuation function $\mathbb V$ with parameter $k$. Write $\bar L$ and $\bar L^{\mathcal C,\mu}$ for the total obligations before and after compression, and $E^*$ and $E^{\mathcal C,\mu;\gamma;*}$ for the respective [greatest re-evaluated equities](greatest-re-evaluated-equity.md).

Write $D=D(L,b;\mathbb V)$ and $D_\gamma^{\mathcal C}=D(L^{\mathcal C,\mu},b^{\mathcal C,\mu,\gamma};\mathbb V)$ for the sets of defaulting nodes before and after compression, where $b^{\mathcal C,\mu,\gamma}$ denotes the compressed liquidity buffers. Suppose compression along $\mathcal C$ is harmful in the sense of the [payment-network definition](portfolio-compression-in-a-payment-network.md). Then all three conclusions hold:

1. $D\cap\mathcal C_{\mathrm{nodes}}\ne\emptyset$.
2. There is an $i\in D_\gamma^{\mathcal C}\cap\mathcal C_{\mathrm{nodes}}$ such that

   $$
   \mathbb V\left(\frac{E_i^{\mathcal C,\mu;\gamma;*}+\bar L_i^{\mathcal C,\mu}}{\bar L_i^{\mathcal C,\mu}}\right)
   <
   \mathbb V\left(\frac{E_i^*+\bar L_i}{\bar L_i}\right).
   $$

3. $\mathbb V$ is not a [zero-recovery valuation](special-valuation-functions.md): there is no $\tilde J\in[0,1]$ for which

   $$
   \mathbb V(y)=\mathbf 1_{\{y\ge1+k\}}+\tilde J\mathbf 1_{\{y<1+k\}}
   \quad\text{for every }y\in\mathbb R.
   $$

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md)
- [Greatest re-evaluated equity](greatest-re-evaluated-equity.md)
- [Special valuation functions](special-valuation-functions.md)

## Proof depends on

- [Sufficient conditions for compression to reduce systemic risk](sufficient-conditions-for-compression-to-reduce-systemic-risk.md)

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 4.3, Theorem 4.7, Equations (26)–(28); Appendix B, proof of Theorem 4.7.
