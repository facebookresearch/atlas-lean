# Sufficient conditions for compression to reduce systemic risk

Let $N$ be the node set of a [payment network with portfolio compression](portfolio-compression-in-a-payment-network.md), with a liabilities matrix $X$ with zero diagonal, a conservative compression cycle $\mathcal C$ with node set $\mathcal C_{\mathrm{nodes}}$, maximal capacity $\mu_{\max}$ and $0<\mu\le\mu_{\max}$, payment obligations $L=VX$, initial margins $JX$, liquidity buffers $b$, $\gamma\in[0,1]$, and a valuation function $\mathbb V$ with parameter $k$. Write $\bar L$ and $\bar L^{\mathcal C,\mu}$ for the total obligations before and after compression, and $E^*$ and $E^{\mathcal C,\mu;\gamma;*}$ for the respective [greatest re-evaluated equities](greatest-re-evaluated-equity.md).

Write $D=D(L,b;\mathbb V)$ and $D_\gamma^{\mathcal C}=D(L^{\mathcal C,\mu},b^{\mathcal C,\mu,\gamma};\mathbb V)$ for the sets of defaulting nodes before and after compression, where $b^{\mathcal C,\mu,\gamma}$ denotes the compressed liquidity buffers.

Each of the following conditions implies

$$
E^*\le E^{\mathcal C,\mu;\gamma;*}
\quad\text{componentwise},\qquad
D_\gamma^{\mathcal C}\subseteq D.
$$

1. $D\cap\mathcal C_{\mathrm{nodes}}=\emptyset$.
2. In both systems take the repayment fraction to be $1$ when total obligations are zero; otherwise use the displayed valuation. Every $i\in\mathcal C_{\mathrm{nodes}}$ satisfies $\mathbb V\left(\frac{E_i^{\mathcal C,\mu;\gamma;\ast}+\bar L_i^{\mathcal C,\mu}}{\bar L_i^{\mathcal C,\mu}}\right) \ge \mathbb V\left(\frac{E_i^\ast+\bar L_i}{\bar L_i}\right)$.

3. Every $i\in\mathcal C_{\mathrm{nodes}}$ satisfies $\mathbb V\left(\frac{E_i^{\mathcal C,\mu;\gamma;\ast}+\bar L_i^{\mathcal C,\mu}}{\bar L_i^{\mathcal C,\mu}}\right)=1$.

4. $D_\gamma^{\mathcal C}\cap\mathcal C_{\mathrm{nodes}}=\emptyset$.
5. $\mathbb V(y)=A$ for every $y\in\mathbb R$, for some $A\in[0,1]$.
6. $\mathbb V=\mathbb V^{\text{zero};\tilde J}$ is the [zero-recovery valuation](special-valuation-functions.md) with parameter $k$, for some $\tilde J\in[0,1]$.

Condition 4 implies condition 3, which implies condition 2. Under condition 1, the stronger conclusions hold:

$$
E_i^*=E_i^{\mathcal C,\mu;0;*}\le E_i^{\mathcal C,\mu;\gamma;*}
\quad(i\in N),\qquad
D_\gamma^{\mathcal C}\subseteq D_0^{\mathcal C}=D.
$$

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md)
- [Greatest re-evaluated equity](greatest-re-evaluated-equity.md)
- [Special valuation functions](special-valuation-functions.md)

## Proof depends on

- [Compression reduces obligations and gross positions](compression-reduces-obligations-and-gross-positions.md)
- [Compression raises initial equities, and fundamental defaults default](compression-raises-initial-equities-and-fundamental-defaults-default.md)
- [Compression lowers a proportional default threshold](compression-lowers-a-proportional-default-threshold.md)
- [Iteration from the initial equity converges to the greatest re-evaluated equity](iteration-from-the-initial-equity-converges-to-the-greatest-re-evaluated-equity.md)
- [Zero-recovery valuation is monotone in equity and obligations](zero-recovery-valuation-is-monotone-in-equity-and-obligations.md)

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 4.3.1, Proposition 4.8; Section 4.3.2, Proposition 4.9, Equations (31)–(33), Corollary 4.10; Section 4.3.3, Proposition 4.12; Appendix B, proofs of Propositions 4.8, 4.9 and 4.12, Equations (B.37)–(B.38).
