# Lau normalized restricted profit function

With output as numeraire and some inputs fixed, maximal profit as a function of normalized variable-input prices and fixed inputs characterizes the short-run technology. Its gradient gives input demands and supply, and its Hessian is symmetric and positive semidefinite in prices.

**Setting.** Output $y=f(x,z)$ with variable inputs $x\in\mathbb{R}^n_+$, fixed inputs $z\in\mathbb{R}^k_+$, $f$ continuous, nondecreasing and concave in $x$, with bounded profit. Normalized prices are $q=w/p\in\mathbb{R}^n_{++}$. The normalized restricted profit function is

$$
\pi^*(q,z)=\sup_{x\ge 0}\{f(x,z)-q\cdot x\}.
$$

**Theorem (Lau 1976).**

1. $\pi^*(\cdot,z)$ is finite, nonincreasing, convex, continuous and bounded below by $f(0,z)$ on $\mathbb{R}^n_{++}$. If $f$ is nondecreasing in $z$ and jointly concave in $(x,z)$, then $\pi^*$ is nondecreasing and concave in $z$.
2. Duality: $f(x,z)=\inf_{q>0}\{\pi^*(q,z)+q\cdot x\}$ for $x\in\mathbb{R}^n_{++}$, so $\pi^*$ determines $f$ on the interior and, by continuity, on its boundary.
3. Where $\pi^*$ is twice differentiable, $x^*(q,z)=-\nabla_q\pi^*$, $y^*=\pi^*-q\cdot\nabla_q\pi^*$, and $\nabla_q^2\pi^*$ is symmetric positive semidefinite.

## Expansion

- Convexity and monotonicity in $q$ follow since $\pi^*$ is a supremum of affine functions decreasing in $q$.
- The recovery formula is Fenchel conjugacy for the concave function $f(\cdot,z)$ on the interior.
- The derivative formulas follow from the envelope property of the conjugate, and the Hessian properties from convexity and symmetry of second derivatives.

## Depends on

None.

## Proof depends on

- [McFadden profit function duality](mcfadden-profit-function-duality.md)

## Sources

- Lau (1976), A characterization of the normalized restricted profit function, Journal of Economic Theory 12(1), 131-163: [doi:10.1016/0022-0531(76)90030-2](https://doi.org/10.1016/0022-0531(76)90030-2)
