# Martingale optimality principle for utility maximization

For the [exponential utility maximization with closed constraints](exponential-utility-maximization-with-closed-constraints.md), suppose that for each $p \in \mathcal A$ there is a process $R^{(p)}$ with $R^{(p)}_T = -\exp(-\alpha(X^{(p)}_T - F))$, with $R^{(p)}_0 = R_0$ a constant not depending on $p$, and with $R^{(p)}$ a supermartingale, and that $R^{(p^*)}$ is a martingale for some $p^* \in \mathcal A$. Then $p^*$ is optimal and $V(x) = R_0$.

## Depends on

- [Exponential utility maximization with closed constraints](exponential-utility-maximization-with-closed-constraints.md)

## Proof

For every $p \in \mathcal A$, the supermartingale property gives

$$E\big[-\exp(-\alpha(X^{(p)}_T - F))\big] = E[R^{(p)}_T] \le R^{(p)}_0 = R_0,$$

and the martingale property gives $E[-\exp(-\alpha(X^{(p^*)}_T - F))] = E[R^{(p^*)}_T] = R_0$. Taking the supremum over $p \in \mathcal A$ shows $V(x) \le R_0$, and the strategy $p^*$ attains $R_0$, so $V(x) = R_0$ and $p^*$ is optimal.

## Sources

- Y. Hu, P. Imkeller and M. Müller, "Utility maximization in incomplete markets", *The Annals of Applied Probability* 15(3):1691–1712, 2005, <https://doi.org/10.1214/105051605000000188>, read from the IMS electronic reprint arXiv:math/0508448v1, which differs from the original only in pagination and typographic detail: Section 2, the three properties of $R^{(p)}$ and (6).
