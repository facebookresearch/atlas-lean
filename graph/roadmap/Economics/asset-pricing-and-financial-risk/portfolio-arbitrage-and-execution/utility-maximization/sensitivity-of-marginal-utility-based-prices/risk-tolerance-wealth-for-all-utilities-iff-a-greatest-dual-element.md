# Risk-tolerance wealth for all utilities exists iff a greatest dual element exists

For the [marginal utility-based prices and risk-tolerance wealth processes](marginal-utility-based-prices-and-risk-tolerance-wealth.md), the following are equivalent:

1. the risk-tolerance wealth process $R(x)$ exists for every initial wealth $x > 0$ and every utility function $U$ satisfying the assumption on $U$ with $u$ finite somewhere;
2. $\mathcal Y(1)$ contains a greatest element $\hat Y$ in the sense that $\hat Y_T \succeq_2 Y_T$ for every $Y \in \mathcal Y(1)$.

## Depends on

- [Marginal utility-based prices and risk-tolerance wealth processes](marginal-utility-based-prices-and-risk-tolerance-wealth.md)

## Proof depends on

- [Risk-tolerance wealth at every wealth level iff the dual optimizers scale](risk-tolerance-wealth-at-every-wealth-iff-dual-optimizers-scale.md)

## Proof route

If $\hat Y$ exists, second-order dominance gives $v(y) = E[V(y\hat Y_T)]$ for every admissible $U$, so the dual optimizers scale and $R(x)$ exists at every $x$. Conversely, the conjugate $V(y) = -\sqrt y$ of $U(x) = -1/(4x)$ selects $\hat Y \in \mathcal Y(1)$ minimizing $-E[\sqrt{Y_T}]$. For a bounded, decreasing, convex, twice continuously differentiable $\varphi$ vanishing on $[y_0, \infty)$ and $\varepsilon > 0$, the function $\varphi(y) - \varepsilon\sqrt y$ is the conjugate of an admissible utility, so the scaling property gives $\tilde Y \in \mathcal Y(1)$ minimizing $E[\varphi(y\tilde Y_T) - \varepsilon\sqrt{y\tilde Y_T}]$ for every $y$; dividing by $\sqrt y$ and letting $y \to \infty$ identifies $\tilde Y$ with $\hat Y$, and letting $\varepsilon \to 0$ gives $E[\varphi(\hat Y_T)] \le E[\varphi(Y_T)]$ for all $Y \in \mathcal Y(1)$, which yields second-order dominance.

## Sources

- D. Kramkov and M. Sîrbu, "Sensitivity analysis of utility-based prices and risk-tolerance wealth processes", *The Annals of Applied Probability* 16(4):2140–2194, 2006, <https://doi.org/10.1214/105051606000000529>, read from the IMS electronic reprint arXiv:math/0702413v1, which differs from the original only in pagination and typographic detail: Section 5, the definition of $\succeq_2$, Theorem 6 and its proof, which uses Theorem 5.
