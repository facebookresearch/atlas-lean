# Qualitative properties of marginal prices hold iff the risk-tolerance wealth process exists

For the [marginal utility-based prices and risk-tolerance wealth processes](marginal-utility-based-prices-and-risk-tolerance-wealth.md), fix $x > 0$, let $y = u'(x)$, and assume the assumptions on $U$ and on the market at $x$. For every family $f$ satisfying the assumption on the claims at $x$, the sensitivity parameters $p'(x)$ and $D(x)$ exist. The following are equivalent:

1. the risk-tolerance wealth process $R(x)$ exists;
2. $p'(x) = 0$ for every family $f$ satisfying the assumption on the claims;
3. $D(x)$ is symmetric for every such family;
4. $D(x)$ is negative semidefinite for every such family;
5. $D(x)$ has full rank for every such family that is also nonredundant.

## Depends on

- [Marginal utility-based prices and risk-tolerance wealth processes](marginal-utility-based-prices-and-risk-tolerance-wealth.md)

## Proof depends on

- [Existence of the risk-tolerance wealth process and second derivatives of value functions](risk-tolerance-wealth-process-and-second-derivatives-of-value-functions.md)

## Proof route

A second-order expansion of $u(x, q)$ around $(x, 0)$, obtained by duality with derivatives $X'(x)$ and $Y'(y)$ of the optimizers, gives explicit formulas for $p'(x)$ and $D(x)$ through the characterization of marginal prices by the subdifferential of $u$. When $R(x)$ exists, $Y'(y) = Y(y)/y$ and the formulas give all four properties. Conversely, vanishing of $p'(x)$ or symmetry of $D(x)$ for suitable one- and two-dimensional claims forces $Y'(y) = Y(y)/y$, so $X'_T(x)$ is a positive multiple of $-U'(X_T(x))/U''(X_T(x))$ and $R(x)$ exists; the remaining implications reduce to these.

## Sources

- D. Kramkov and M. Sîrbu, "Sensitivity analysis of utility-based prices and risk-tolerance wealth processes", *The Annals of Applied Probability* 16(4):2140–2194, 2006, <https://doi.org/10.1214/105051606000000529>, read from the IMS electronic reprint arXiv:math/0702413v1, which differs from the original only in pagination and typographic detail: Sections 3–4, Theorems 1 and 3; Section 6, Theorems 8 and 9 with the proof of Theorem 9.
