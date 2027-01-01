# Frisch elasticity formula under want independence

When utility is additively separable across goods, every own- and cross-price elasticity of demand is determined by income elasticities, budget shares and a single number, the money flexibility.

**Setting.** Let $u(x)=\sum_{i=1}^nu_i(x_i)$ with each $u_i$ of class $C^2$, $u_i'>0$ and $u_i''<0$, and let $x(p,m)\in\mathbb{R}^n_{++}$ be the interior demand with multiplier $\lambda(p,m)>0$, $u_i'(x_i)=\lambda p_i$. Define budget shares $w_i=p_ix_i/m$, income elasticities $\eta_i=(m/x_i)\,\partial x_i/\partial m$, price elasticities $\varepsilon_{ij}=(p_j/x_i)\,\partial x_i/\partial p_j$, and the money flexibility

$$
\phi=\frac{m}{\lambda}\frac{\partial\lambda}{\partial m}<0 .
$$

**Theorem (Frisch 1959).** For all $i,j$,

$$
\varepsilon_{ij}=\delta_{ij}\frac{\eta_i}{\phi}-\eta_i\,w_j\Bigl(1+\frac{\eta_j}{\phi}\Bigr),
$$

where $\delta_{ij}$ is the Kronecker delta. In particular cross elasticities are proportional to $\eta_i$, and every good is normal, since $\eta_i=\phi\,u_i'/(x_iu_i'')>0$.

## Depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Barten's fundamental matrix equation](barten-fundamental-matrix-equation.md)

## Sources

- [Frisch (1959), A complete scheme for computing all direct and cross demand elasticities in a model with many sectors, Econometrica 27](https://doi.org/10.2307/1909441)
