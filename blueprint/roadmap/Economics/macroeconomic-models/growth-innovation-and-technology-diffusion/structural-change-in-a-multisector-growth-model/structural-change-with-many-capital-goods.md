# Structural change with many capital goods

Modify the [multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md), with $F(K, N) = K^\alpha N^{1-\alpha}$, so that
capital is an aggregate of the outputs of $\kappa$ capital-producing sectors $m_1, \dots, m_\kappa$. Sector $m_j$ produces $F^{m_j} = A_{m_j}n_{m_j}k_{m_j}^\alpha$, and

$$G = \Bigl(\sum_{j=1}^\kappa\xi_{m_j}(F^{m_j})^{(\mu-1)/\mu}\Bigr)^{\mu/(\mu-1)},\qquad \mu > 0,\ \xi_{m_j} > 0,\ \sum_j\xi_{m_j} = 1,$$

replaces the manufacturing output $F^m$, with $\dot k = G - c_m - (\delta + \nu)k$. Let $G_{m_j}$ be the marginal product of $F^{m_j}$ in $G$. At a statically efficient allocation:

1. All sectors use the capital–labour ratio $k$, and $G_{m_j}A_{m_j} = G_{m_i}A_{m_i}$ for all $i, j$.
2. For all capital-producing sectors $i, j$,

    $$\frac{n_{m_j}}{n_{m_i}} = \Bigl(\frac{\xi_{m_j}}{\xi_{m_i}}\Bigr)^\mu\Bigl(\frac{A_{m_i}}{A_{m_j}}\Bigr)^{1-\mu},\qquad \frac{\dot n_{m_j}}{n_{m_j}} - \frac{\dot n_{m_i}}{n_{m_i}} = (1 - \mu)(\gamma_{m_i} - \gamma_{m_j}) .$$

3. With $A_m = G_{m_1}A_{m_1}$, the consumption-sector prices in units of the capital aggregate are $p_i = A_m/A_i$. So relative prices and relative employment
    among consumption sectors are as in the baseline, with $A_m$ in place of manufacturing TFP.

*Proof.*

*Part 1.* All production functions have the same capital share, so equal marginal rates of substitution give equal capital–labour ratios, all equal to $k$.
Equal value marginal products of labour in the capital sectors,

$$G_{m_j}(1 - \alpha)A_{m_j}k^\alpha = G_{m_i}(1 - \alpha)A_{m_i}k^\alpha ,$$

give the second claim.

*Part 2.* For CES, $G_{m_j} = \xi_{m_j}(G/F^{m_j})^{1/\mu}$. Part 1 then gives $(F^{m_j}/F^{m_i})^{1/\mu} = \xi_{m_j}A_{m_j}/(\xi_{m_i}A_{m_i})$. Since $F^{m_j}/F^{m_i} = A_{m_j}n_{m_j}/(A_{m_i}n_{m_i})$, the employment ratio follows,
and differentiating its logarithm gives the growth rates.

*Part 3.* Equal value marginal products of labour between consumption sector $i$ and sector $m_1$ give $p_iA_i = G_{m_1}A_{m_1}$. $\square$

The source states parts 2–3 in its Section 5 with the derivation in its Appendix. Its further statement that the aggregate equilibrium is the baseline one
when the growth rate of $A_m$ is constant is not stated here. The proof is this page's own.

## Depends on

- [Multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md)

## Proof depends on

None.

## Sources

- L. R. Ngai and C. A. Pissarides, "Structural change in a multisector model of growth", *American Economic Review* 97(1):429–443, 2007, <https://doi.org/10.1257/000282807780323460>, Section 5, equations (32)–(33), and the Appendix on many capital-producing sectors.
