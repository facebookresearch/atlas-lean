# Duality for utility maximization with random endowments

For the [utility maximization with random endowments](utility-maximization-with-random-endowments.md), assume $u(x, q) < \infty$ for some $(x, q) \in \mathcal K$. Then:

1. $u$ is finite on $\mathcal K$; for each $(y, r) \in \mathcal L$ there is $c > 0$ with $v(cy, cr)$ finite; and $u$ and $v$ are conjugate:

    $$u(x, q) = \inf_{(y, r) \in \mathcal L}\{v(y, r) + xy + \langle q, r\rangle\}, \qquad v(y, r) = \sup_{(x, q) \in \mathcal K}\{u(x, q) - xy - \langle q, r\rangle\};$$

2. the dual problem has a unique solution $\hat Y(y, r)$ whenever $v(y, r) < \infty$.

If instead $v(y, r) < \infty$ for all $(y, r) \in \mathcal L$ (without assuming that $u(x, q) < \infty$ for some $(x, q)$), then items 1 and 2 hold, the subdifferential of $u$ maps $\mathcal K$ into $\mathcal L$, the primal problem has a unique solution $\hat X(x, q)$ for every $(x, q) \in \mathcal K$, and for $(y, r) \in \partial u(x, q)$

$$\hat Y_T(y, r) = U'(\hat X_T(x, q) + \langle q, f\rangle), \qquad E[\hat Y_T(y, r)(\hat X_T(x, q) + \langle q, f\rangle)] = xy + \langle q, r\rangle.$$

## Depends on

- [Utility maximization with random endowments](utility-maximization-with-random-endowments.md)

## Proof depends on

- [Bipolar relations for terminal wealth with random endowments](bipolar-relations-for-wealth-with-random-endowments.md)

## Proof route

In terms of the solid sets $\mathcal C(x, q)$ and $\mathcal D(y, r)$, $u(x, q) = \sup_{g \in \mathcal C(x, q)} E[U(g)]$ and $v(y, r) = \inf_{h \in \mathcal D(y, r)} E[V(h)]$. The bipolar relations put these families in the setting of the abstract duality theorems for utility maximization on convex solid sets of random variables, which give conjugacy, existence and uniqueness of the dual minimizer, and, when $v$ is finite on $\mathcal L$, existence of the primal maximizer with the first-order relation $\hat Y_T = U'(\hat g)$.

## Sources

- J. Hugonnier and D. Kramkov, "Optimal investment with random endowments in incomplete markets", *The Annals of Applied Probability* 14(2):845–864, 2004, <https://doi.org/10.1214/105051604000000134>, read from the IMS electronic reprint arXiv:math/0405293v1, which differs from the original only in pagination and typographic detail: Section 2, Theorems 1 and 2; Section 3, the proofs of Theorems 1 and 2.
