# Panzar-Willig multiproduct scale economies

The degree of multiproduct scale economies, joint cost over the marginal-cost value of output, equals the reciprocal of one plus the elasticity of ray average cost, and equals the local elasticity of scale of the underlying technology at cost-minimizing input bundles.

**Setting.** Inputs $x\in\mathbb{R}^n_+$ with prices $w\in\mathbb{R}^n_{++}$; a smooth transformation function $\phi(x,y)$ with technology $\{\phi\le 0\}$; cost $C(y)=\min\{w\cdot x:\phi(x,y)\le 0\}$ differentiable at $y\in\mathbb{R}^m_{+}\setminus\{0\}$ with $C(y)>0$ and $\sum_iy_iC_i(y)>0$. The degree of scale economies is $S(y)=C(y)/\sum_iy_iC_i(y)$.

**Theorem (Panzar and Willig 1977).**

1. With ray average cost $RAC(t)=C(ty)/t$, at $t=1$,

    $$
    S(y)=\frac{1}{1+\varepsilon(y)},\qquad \varepsilon(y)=\frac{d\ln RAC(t)}{d\ln t}\Big|_{t=1},
    $$

    so $S>1$ iff the derivative of ray average cost at $t=1$ is negative.
2. If $x^*$ is cost-minimizing for $y$, with $\nabla_x\phi(x^*,y)\neq 0$, Lagrange multiplier $\mu>0$, $\sum_iy_i\partial\phi/\partial y_i(x^*,y)\neq 0$, and $C_i=\mu\,\partial\phi/\partial y_i$, then $S(y)$ equals the technology's local scale elasticity

    $$
    S(y)=-\frac{\sum_jx_j^*\,\partial\phi/\partial x_j}{\sum_iy_i\,\partial\phi/\partial y_i}\Big|_{(x^*,y)}.
    $$

## Depends on

- [Multiproduct cost concepts](multiproduct-cost-concepts.md)

## Proof depends on

- [Multiproduct cost concepts](multiproduct-cost-concepts.md)

## Sources

- Panzar and Willig (1977), Economies of scale in multi-output production, Quarterly Journal of Economics 91(3), 481-493: [doi:10.2307/1885979](https://doi.org/10.2307/1885979)
