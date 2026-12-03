# The marginal-utility density need not give a martingale measure

Let $T = 1$, let $\mathcal F_0$ be trivial, $c = 0$, $U(x) = 1 - e^{-x}$, and let $\Delta S_1 = S_1 - S_0$ be real-valued, symmetric ($\Delta S_1$ and $-\Delta S_1$ have the same law), not almost surely zero, and not integrable. In the [discrete-time utility maximization problem](discrete-time-utility-maximization-problem.md), no-arbitrage holds, the unique optimal strategy is $\varphi^*_1 = 0$, and the measure $Q$ with $dQ/dP = U'(V^{0,\varphi^*}_1)/E\, U'(V^{0,\varphi^*}_1)$ is $P$ itself, under which $S$ is not a martingale.

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof

Strategies are constants $\varphi \in \mathbb R$. By symmetry and $\Delta S_1 \ne 0$ with positive probability, $\Delta S_1 > 0$ and $\Delta S_1 < 0$ both have positive probability, so for $\varphi \ne 0$ the gain $\varphi \Delta S_1$ is negative with positive probability, and (NA) holds. For $\varphi \ne 0$, by symmetry,

$$E\, e^{-\varphi \Delta S_1} \ge E[e^{|\varphi| |\Delta S_1|} 1_{\{\varphi \Delta S_1 < 0\}}] = \frac12 E[e^{|\varphi| |\Delta S_1|} 1_{\{\Delta S_1 \ne 0\}}] \ge \frac12 |\varphi|\, E|\Delta S_1| = \infty,$$

using $e^u \ge u$. So $E\, U(\varphi \Delta S_1) = 1 - E\, e^{-\varphi \Delta S_1} = -\infty$ for $\varphi \ne 0$, while $E\, U(0) = 0$. Hence $\varphi^* = 0$ is the unique optimizer, $U'(0) = 1$, $dQ/dP = 1$ and $Q = P$. Under $P$, $\Delta S_1$ is not integrable, so $S$ is not a $P$-martingale.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 6, Remark 6.1.
