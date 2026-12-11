# Existence of the risk-tolerance wealth process and second derivatives of value functions

For the [marginal utility-based prices and risk-tolerance wealth processes](marginal-utility-based-prices-and-risk-tolerance-wealth.md), assume the assumption on $U$, fix $x > 0$ and let $y = u'(x)$. The following are equivalent:

1. the risk-tolerance wealth process $R(x)$ exists;
2. $u$ is twice differentiable at $x$ and $(u'(x))^2/u''(x) = E\big[(U'(X_T(x)))^2/U''(X_T(x))\big]$;
3. $v$ is twice differentiable at $y$ and $y^2v''(y) = E[Y_T(y)^2V''(Y_T(y))]$.

In that case $R_0(x) = -u'(x)/u''(x)$, $R(x)Y(y)$ is a uniformly integrable martingale, and in probability $(X_T(x + \varepsilon) - X_T(x))/\varepsilon \to R_T(x)/R_0(x)$ and $(Y_T(y + \varepsilon) - Y_T(y))/\varepsilon \to Y_T(y)/y$ as $\varepsilon \to 0$.

## Depends on

- [Marginal utility-based prices and risk-tolerance wealth processes](marginal-utility-based-prices-and-risk-tolerance-wealth.md)

## Proof route

The two second-order identities are equivalent by the duality between $u$, $v$ and their optimizers. If $R(x)$ exists, $R(x)/X(x)$ is a bounded martingale under the measure with density $X_T(x)Y_T(y)/(xy)$, so $R(x)Y(y)$ is a uniformly integrable martingale; expanding $u$ along $X_T(x) + \Delta x\,R_T(x)/R_0(x)$ and $v$ along $Y_T(y)(1 + \Delta y/y)$, together with $U''(X_T(x))R_T(x) = -Y_T(y)$, gives both second derivatives. Conversely, the identity for $v$ and perturbations $Y(y)(1 + \varepsilon N)$ inside the dual set make the bounded variable $1/A(X_T(x))$ have the same expectation under a dense family of measures, so it is replicable with $X(x)$ as numéraire, and $X_T(x)/A(X_T(x)) = -U'(X_T(x))/U''(X_T(x))$ is the terminal value of a maximal wealth process.

## Sources

- D. Kramkov and M. Sîrbu, "Sensitivity analysis of utility-based prices and risk-tolerance wealth processes", *The Annals of Applied Probability* 16(4):2140–2194, 2006, <https://doi.org/10.1214/105051606000000529>, read from the IMS electronic reprint arXiv:math/0702413v1, which differs from the original only in pagination and typographic detail: Section 5, Theorem 4 with its proof and Remark 2; Appendix B, Theorem B.1.
