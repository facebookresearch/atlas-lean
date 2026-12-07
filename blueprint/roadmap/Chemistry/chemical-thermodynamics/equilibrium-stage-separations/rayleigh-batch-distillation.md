# Rayleigh balance for simple binary batch distillation

A batch still loses both liquid inventory and a component as vapor is withdrawn. The instantaneous vapor composition determines how much liquid remains; it is not the composition of all the distillate collected so far.

Consider one well-mixed, nonreacting liquid phase at fixed pressure, with no feed, reflux or other outlet and negligible vapor and condenser holdup. Let $W_0,W_1>0$ be initial and final liquid amounts in moles and $0<x_1<x_0<1$ the corresponding liquid mole fractions of A. The vapor removed is in equilibrium with the current liquid: its mole fraction $y(x)$ is continuous and exceeds $x$ throughout $[x_1,x_0]$. Along a differentiable withdrawal path with positive holdup and composition in this interval, the component balance is $d(Wx)=y(x)\,dW$. Then

$$
\log\frac{W_0}{W_1}=\int_{x_1}^{x_0}\frac{dx}{y(x)-x}.
$$

Indeed, expanding the differential gives $W\,dx=(y-x)\,dW$. Integrating $dW/W$ gives the logarithm, with both limits reversed to make the displayed integral positive. If the relative volatility is constant at $\alpha>1$, partial fractions give

$$
\log\frac{W_0}{W_1}=\frac{1}{\alpha-1}\left(\log\frac{x_0}{x_1}+\alpha\log\frac{1-x_1}{1-x_0}\right).
$$

For example, $\alpha=2$, $x_0=1/2$ and $x_1=1/3$ give $W_1/W_0=3/8$. The average distillate mole fraction from the total component balance is then $3/5$, whereas the last vapor withdrawn has mole fraction $1/2$.

## Depends on

- [Binary relative volatility](binary-relative-volatility.md), for the constant-volatility specialization.
- [Mole fraction of a component](../../amounts-and-stoichiometry/amount-of-substance-and-molar-mass/mole-fraction.md)

## Proof depends on

- [Derivative of an integral at its moving endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), applied in the interior to an antiderivative of $1/(y-x)$, with continuous endpoint limits.
- [Binary relative volatility](binary-relative-volatility.md), to substitute the equilibrium curve before integration.

## Sources

- Phillip C. Wankat, *Separation Process Engineering*, 4th ed., [§9.2.1, Mixed Distillate Product](https://www.informit.com/articles/article.aspx?p=2738308&seqNum=3), and [§9.3, Simple Binary Batch Distillation](https://www.informit.com/articles/article.aspx?p=2738308&seqNum=4), Eqs. (9-3)–(9-8) for the balances, (9-10) for the equilibrium integral, and (9-13) for constant relative volatility.
