# Risk-tolerance wealth at every wealth level iff the dual optimizers scale

For the [marginal utility-based prices and risk-tolerance wealth processes](marginal-utility-based-prices-and-risk-tolerance-wealth.md), assume the assumption on $U$. Then the risk-tolerance wealth process $R(x)$ exists for every $x > 0$ if and only if the dual optimizers satisfy $Y(y) = yY(1)$ for all $y > 0$.

## Depends on

- [Marginal utility-based prices and risk-tolerance wealth processes](marginal-utility-based-prices-and-risk-tolerance-wealth.md)

## Proof depends on

- [Existence of the risk-tolerance wealth process and second derivatives of value functions](risk-tolerance-wealth-process-and-second-derivatives-of-value-functions.md)

## Proof route

If $Y(y) = yY(1)$, then $v(y) = E[V(yY_T(1))]$, whose second derivative is $E[V''(Y_T(y))(Y_T(y)/y)^2]$, so the dual second-order identity holds at every $y$ and $R(x)$ exists at every $x$. Conversely, existence of $R(x)$ at every $x$ gives $\frac{d}{dy}(Y_T(y)/y) = 0$ in probability; on a finite probability space this yields the scaling at once, and in general a series of lemmas on the dual optimizers upgrades it to $Y(y) = yY(1)$.

## Sources

- D. Kramkov and M. Sîrbu, "Sensitivity analysis of utility-based prices and risk-tolerance wealth processes", *The Annals of Applied Probability* 16(4):2140–2194, 2006, <https://doi.org/10.1214/105051606000000529>, read from the IMS electronic reprint arXiv:math/0702413v1, which differs from the original only in pagination and typographic detail: Section 5, Theorem 5 with its proof and Lemmas 10–13.
