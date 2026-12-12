# Finiteness of the dual reduces to the problem without endowments

For the [utility maximization with random endowments](utility-maximization-with-random-endowments.md), $v(y, r) < \infty$ for all $(y, r) \in \mathcal L$ if and only if $\tilde w(y) < \infty$ for all $y > 0$. In that case $\tilde w(y) = \inf_{p \in \mathcal P} v(y, yp)$, and the infimum is attained.

## Depends on

- [Utility maximization with random endowments](utility-maximization-with-random-endowments.md)

## Proof depends on

- [Duality for utility maximization with random endowments](duality-for-utility-maximization-with-random-endowments.md)

## Proof route

The convex function $\hat w(y) = \inf_{p \in \mathcal P} v(y, yp)$ and $\tilde w$ are both conjugate to $u(\cdot, 0)$, by the conjugacy with endowments and the duality for the problem without endowments, so they coincide. If $\hat w$ is finite, the convex set of $(y, r) \in \mathcal L$ with $v(y, r) < \infty$ is stable under scaling by factors at least one, its closure contains the origin, and its positive multiples cover $\mathcal L$; this forces it to be all of $\mathcal L$.

## Sources

- J. Hugonnier and D. Kramkov, "Optimal investment with random endowments in incomplete markets", *The Annals of Applied Probability* 14(2):845–864, 2004, <https://doi.org/10.1214/105051604000000134>, read from the IMS electronic reprint arXiv:math/0405293v1, which differs from the original only in pagination and typographic detail: Section 2, Lemma 2 and its proof.
