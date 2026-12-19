# Hicks-Marshall laws of derived demand

In a competitive constant-returns industry, the price elasticity of demand for a factor is a cost-share weighted combination of substitution possibilities and the elasticity of product demand. This yields Marshall's laws, with Hicks's qualification about the factor share.

**Setting.** A competitive industry has unit cost $c(w)$, twice differentiable and linearly homogeneous on $\mathbb{R}^n_{++}$ with $c_i>0$; output price $p=c(w)$; product demand $Y=D(p)$ with $D>0$ differentiable and elasticity $\eta=-pD'(p)/D(p)>0$; other factor prices fixed. Factor demand is $x_i=D(c(w))\,c_i(w)$, with cost shares $s_i=w_ic_i/c$ and Allen elasticities $\sigma_{ij}$.

**Theorem (Hicks 1932).** The own-price elasticity of derived demand is

$$
\frac{\partial\ln x_i}{\partial\ln w_i}=s_i\sigma_{ii}-s_i\eta=-\sum_{j\neq i}s_j\sigma_{ij}-s_i\eta.
$$

With two factors and $\sigma=\sigma_{12}$,

$$
\frac{\partial\ln x_1}{\partial\ln w_1}=-\big[(1-s_1)\sigma+s_1\eta\big].
$$

Hence factor demand is more elastic when $\sigma$ or $\eta$ is larger, and a larger cost share raises the elasticity iff $\eta>\sigma$.

## Depends on

- [Allen-Uzawa and Morishima elasticities](../separability-and-activity-analysis/elasticities-of-substitution.md)

## Proof depends on

- [Allen-Uzawa and Morishima elasticities](../separability-and-activity-analysis/elasticities-of-substitution.md)

## Sources

- Hicks (1932), The Theory of Wages, Macmillan; the verified record is the 1963 second edition: [doi:10.1007/978-1-349-00189-7](https://doi.org/10.1007/978-1-349-00189-7)
