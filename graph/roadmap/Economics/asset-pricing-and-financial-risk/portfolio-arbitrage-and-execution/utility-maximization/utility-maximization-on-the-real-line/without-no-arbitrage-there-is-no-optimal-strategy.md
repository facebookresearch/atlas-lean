# Without no-arbitrage there is no optimal strategy of finite value

In the [discrete-time utility maximization problem](discrete-time-utility-maximization-problem.md), let $U$ be strictly increasing and suppose that the no-arbitrage condition (NA) fails. Then for no initial capital $c$ is there a strategy $\varphi^* \in \Phi(U, c)$ with $u(c) = E\, U(V^{c,\varphi^*}_T) < \infty$.

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof

Suppose $\varphi^*$ were such a strategy, and let $\hat\varphi$ violate (NA): $V^{0,\hat\varphi}_T \ge 0$ almost surely and $P(V^{0,\hat\varphi}_T > 0) > 0$. Then

$$V^{c,\varphi^* + \hat\varphi}_T = V^{c,\varphi^*}_T + V^{0,\hat\varphi}_T \ge V^{c,\varphi^*}_T,$$

 with strict inequality on a set of positive probability, so $U(V^{c,\varphi^* + \hat\varphi}_T) \ge U(V^{c,\varphi^*}_T)$ with strict inequality there. Since $E\, U(V^{c,\varphi^*}_T)$ is finite, $E\, U(V^{c,\varphi^*}_T)^-$ is finite, so $E\, U(V^{c,\varphi^* + \hat\varphi}_T)$ is well defined, $\varphi^* + \hat\varphi \in \Phi(U, c)$, and

$$E\, U(V^{c,\varphi^* + \hat\varphi}_T) > E\, U(V^{c,\varphi^*}_T) = u(c)$$

(the difference of the utilities is nonnegative and positive on a set of positive probability), contradicting the definition of $u(c)$.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 3, Proposition 3.1 and its proof.
