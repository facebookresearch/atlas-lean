# Exact quotient relation between the Ruelle and Selberg zeta functions

On any compact oriented hyperbolic surface $M = \Gamma \backslash \mathbb{H}^2$ of genus $g \ge 2$, the Ruelle dynamical zeta function $\zeta_R(s) = \prod_{\gamma \in \mathcal{P}} (1 - e^{-s\ell(\gamma)})$ equals the exact meromorphic quotient $Z_S(s) / Z_S(s + 1)$ of the Selberg zeta function for all $s \in \mathbb{C}$.

Let $M = \Gamma \backslash \mathbb{H}^2$ be a compact oriented hyperbolic surface of constant curvature $K = -1$ and genus $g \ge 2$, with primitive oriented closed geodesics $\gamma \in \mathcal{P}$ of lengths $\ell(\gamma) > 0$.

**Theorem (Selberg–Ruelle quotient identity).** For all $s \in \mathbb{C}$ with $\operatorname{Re} s > 1$, the convergent Euler products satisfy

$$
\zeta_R(s) = \prod_{\gamma \in \mathcal{P}} \bigl(1 - e^{-s\ell(\gamma)}\bigr) = \frac{\prod_{\gamma \in \mathcal{P}} \prod_{k=0}^\infty \bigl(1 - e^{-(s+k)\ell(\gamma)}\bigr)}{\prod_{\gamma \in \mathcal{P}} \prod_{k=0}^\infty \bigl(1 - e^{-(s+1+k)\ell(\gamma)}\bigr)} = \frac{Z_S(s)}{Z_S(s + 1)}.
$$

By analytic continuation, the identity $\zeta_R(s) = Z_S(s) / Z_S(s + 1)$ holds as an equality of meromorphic functions on all of $\mathbb{C}$. In particular, for every $s_0 \in \mathbb{C}$,

$$
\operatorname{ord}_{s = s_0} \zeta_R(s) = \operatorname{ord}_{s = s_0} Z_S(s) - \operatorname{ord}_{s = s_0 + 1} Z_S(s).
$$

## Depends on

- [Hyperbolic geodesic flow as a homogeneous flow on $\Gamma \backslash \mathrm{PSL}(2, \mathbb{R})$](hyperbolic-geodesic-flow-as-homogeneous-flow.md)
- [Ruelle dynamical zeta function](../dynamical-zeta-functions-and-torsion/ruelle-dynamical-zeta-function.md)
- [Selberg zeta function, entire continuation, and functional equation](../dynamical-zeta-functions-and-torsion/selberg-zeta-function-and-functional-equation.md)

## Proof depends on

- [Ruelle dynamical zeta function](../dynamical-zeta-functions-and-torsion/ruelle-dynamical-zeta-function.md)
- [Selberg zeta function, entire continuation, and functional equation](../dynamical-zeta-functions-and-torsion/selberg-zeta-function-and-functional-equation.md)

## Sources

- D. Fried, *Fuchsian groups and Reidemeister torsion*, Contemp. Math. 53 (1986), 141–163, §1, [DOI: 10.1090/conm/053/853556](https://doi.org/10.1090/conm/053/853556).
- S. Dyatlov and M. Zworski, *Ruelle zeta function at zero for surfaces*, Invent. Math. 210 (2017), no. 1, 211–229, §1, [DOI: 10.1007/s00222-017-0727-3](https://doi.org/10.1007/s00222-017-0727-3).
