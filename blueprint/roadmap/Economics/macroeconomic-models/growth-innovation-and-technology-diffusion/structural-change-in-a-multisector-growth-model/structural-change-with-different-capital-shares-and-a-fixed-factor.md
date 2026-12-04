# Structural change with different capital shares and a fixed factor

Modify the [multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md) so that sector $i$ produces

$$F^i = A_ik_i^{\alpha_i}z_i^{1-\alpha_i-\beta_i}n_i,$$

where $\alpha_i, \beta_i > 0$ are the capital and labour shares and $z_i = Z_i/N_i$ is a fixed factor per worker. Assume $\alpha_i + \beta_i = 1$ for $i \ne 1$ and $\alpha_1 + \beta_1 < 1$, so the
fixed factor $Z_1 > 0$ is used only in sector 1, and $1 \ne m$. Let $N_1 = n_1L$ with the labour force $L$ growing at rate $\nu$, and let $Z_1$ be constant. At a statically
efficient allocation with all employment shares positive, $k_i = \lambda_ik_m$ for every sector $i$, with

$$\lambda_i = \frac{\beta_m\alpha_i}{\beta_i\alpha_m} .$$

*Proof.* With $K_i = n_ik_iL$, the marginal rate of substitution between labour and capital in sector $i$ is $(\beta_i/\alpha_i)k_i$. Equating it across sectors gives the claim. $\square$

A numerical static optimization with three sectors and $\varepsilon = 0.5$ matches the ratios $k_i/k_m$ to $10^{-8}$.

The source states this in its Appendix, with its modified price, employment and growth relations for this case, which are not stated here. The proof is this page's own.

## Depends on

- [Multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md)

## Proof depends on

None.

## Sources

- L. R. Ngai and C. A. Pissarides, "Structural change in a multisector model of growth", *American Economic Review* 97(1):429–443, 2007, <https://doi.org/10.1257/000282807780323460>, Appendix, "Capital shares and fixed factors".
