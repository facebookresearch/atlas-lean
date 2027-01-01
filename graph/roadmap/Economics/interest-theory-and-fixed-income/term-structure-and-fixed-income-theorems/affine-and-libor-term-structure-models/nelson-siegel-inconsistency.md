# Filipovic: Nelson-Siegel family is inconsistent with arbitrage-free dynamics

No arbitrage-free forward-rate model that is nondeterministic given the initial curve keeps its forward curves inside the Nelson-Siegel family, so the popular curve-fitting family cannot be the state space of a nontrivial term-structure model.

**Setting.** In Musiela parametrization, $r_t(x)=f(t,t+x)$, $x\ge0$. The Nelson-Siegel family is $G(x,z)=z_1+(z_2+z_3x)e^{-z_4x}$ with $z\in\mathcal{Z}=\mathbb{R}^3\times(0,\infty)$. An HJM model under the pricing measure satisfies

$$
\mathrm{d}r_t(x)=\Big(\partial_xr_t(x)+\sigma_t(x)\cdot\int_0^x\sigma_t(u)\,\mathrm{d}u\Big)\mathrm{d}t+\sigma_t(x)\cdot\mathrm{d}W_t .
$$

**Theorem (Filipovic 1999).** Let $Z$ be a $\mathcal{Z}$-valued Itô process such that $r_t=G(\cdot,Z_t)$ is an HJM model. Then $\sigma\equiv0$: the forward curve evolves deterministically given the initial curve. Hence an arbitrage-free model whose curves stay in the family has zero forward-curve volatility. The diffusion of $Z$ itself need not vanish: with $z_2=z_3=0$ and $z_1$ constant the curve does not depend on $z_4$, which may be random.

## Expansion

- Apply Itô's formula to $G(x,Z_t)$ and match the result with the HJM dynamics for every $x\ge0$.
- The volatility must lie in the span of $\partial_zG(x,z)$; the drift condition then involves products of these functions.
- Compare the coefficients of the linearly independent functions $x^ke^{-jz_4x}$ to force the forward-curve volatility to vanish.

## Depends on

- [Zero-coupon bond price process](zero-coupon-bond-price-process.md)

## Proof depends on

None.

## Sources

- [D. Filipovic, A note on the Nelson-Siegel family, Mathematical Finance 9 (1999), 349-359](https://doi.org/10.1111/1467-9965.00073)
