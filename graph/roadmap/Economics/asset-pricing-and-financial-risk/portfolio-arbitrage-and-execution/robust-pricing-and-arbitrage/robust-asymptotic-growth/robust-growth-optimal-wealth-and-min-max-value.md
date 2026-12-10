# Robust growth-optimal wealth and the min–max value

For the [robust asymptotic growth problem](robust-asymptotic-growth-problem.md), let $\eta^* \in \mathcal H_{\lambda^*}$ with $\eta^*(x_0) = 1$ and $V^*_t = e^{\lambda^* t}\eta^*(X_t)$. Then $V^* \in \mathcal V$, $g(V^*; P) \ge \lambda^*$ for every $P \in \Pi^*$, and

$$\lambda^* = \sup_{V \in \mathcal V}\inf_{P \in \Pi^*} g(V; P) = \inf_{P \in \Pi^*}\sup_{V \in \mathcal V} g(V; P).$$

## Depends on

- [Robust asymptotic growth problem](robust-asymptotic-growth-problem.md)

## Proof route

Itô's formula and $L\eta^* = -\lambda^*\eta^*$ give $V^* = 1 + \int_0^\cdot V^*_s\nabla\log\eta^*(X_s)'\,dX_s$ up to each $\zeta_n$, and non-explosion under $\Pi$ removes the localization; the definition of $\Pi^*$ then gives $g(V^*; P) \ge \lambda^*$. For the upper bound, the principal eigenpairs $(\lambda^*_n, \eta^*_n)$ on the bounded domains $E_n$ produce measures $P^*_n \in \Pi^*$, under which $X$ is recurrent in $E_n$ with drift $c\nabla\log\eta^*_n$, and the wealth process $e^{\lambda^*_n t}\eta^*_n(X_t)$ is a numéraire; so no wealth process grows faster than $\lambda^*_n$ under $P^*_n$, and $\lambda^*_n \downarrow \lambda^*$.

## Sources

- C. Kardaras and S. Robertson, "Robust maximization of asymptotic growth", *The Annals of Applied Probability* 22(4):1576–1610, 2012, <https://doi.org/10.1214/11-AAP802>, read from the IMS electronic reprint arXiv:1005.3454v4, which differs from the original only in pagination and typographic detail: Section 2.1, Theorem 2.1 and its proof.
