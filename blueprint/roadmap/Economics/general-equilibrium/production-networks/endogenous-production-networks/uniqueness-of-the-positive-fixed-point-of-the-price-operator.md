# Uniqueness of the positive fixed point of the price operator

Consider an [economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md) and its [price operator](fixed-points-of-the-price-operator.md) $\kappa$ on $\mathbb{R}^n_{>0}$.

Call $\kappa$ *strictly subhomogeneous* if, for every $P \in \mathbb{R}^n_{>0}$, every $t \in (0, 1)$ and every $i$,

$$\kappa_i(tP) > t\, \kappa_i(P).$$

**Theorem.**

1. If $\kappa$ is strictly subhomogeneous, it has at most one fixed point in $\mathbb{R}^n_{>0}$.
2. Suppose that, for every $i$ and $S_i$, the formula defining $K_i(S_i, A_i(S_i), P)$, read as an infimum, is finite for all $P \in \mathbb{R}^n_{\ge 0}$. Define $\kappa$ on $\mathbb{R}^n_{\ge 0}$ by the same formula. If $\kappa_i(0) > 0$ for every $i$, then $\kappa$ is strictly subhomogeneous on $\mathbb{R}^n_{>0}$.

So the economy has at most one equilibrium price vector under either hypothesis, because every equilibrium price vector is a positive fixed point of $\kappa$.

**Proof.**

1. Let $P, Q \in \mathbb{R}^n_{>0}$ be fixed points, and let $\nu = \min_i P_i / Q_i > 0$, attained at some index $r$. Suppose $\nu < 1$. Since $\nu Q \le P$ and $\kappa$ is nondecreasing ([fixed points of the price operator](fixed-points-of-the-price-operator.md), part 1),

    $$P_r = \kappa_r(P) \ge \kappa_r(\nu Q) > \nu\, \kappa_r(Q) = \nu Q_r = P_r,$$

    a contradiction. Hence $\nu \ge 1$, that is, $P \ge Q$. Exchanging $P$ and $Q$ gives $Q \ge P$, so $P = Q$.

2. *Concavity.* Fix $i$ and $S_i$. The function $P \mapsto K_i(S_i, A_i(S_i), P)$ is the cost function of the set $V$ of input bundles $(L_i, X_i)$ with $F_i = 1$, evaluated at the input prices $(1, P)$. The set $V$ is nonempty, and for nonnegative prices its costs are bounded below by $0$. So the cost function is [concave](../../../producer-theory/cost-function/concave-on-cost-fn.md) on the convex set of nonnegative input prices, and its composition with the affine map $P \mapsto (1, P)$ is concave on $\mathbb{R}^n_{\ge 0}$. A minimum of finitely many concave functions is concave, so each $\kappa_i$ is concave on $\mathbb{R}^n_{\ge 0}$.

    *Strict subhomogeneity.* For $P \in \mathbb{R}^n_{>0}$ and $t \in (0,1)$, concavity at the points $0$ and $P$ gives

    $$\kappa_i(tP) \ge (1 - t)\, \kappa_i(0) + t\, \kappa_i(P) > t\, \kappa_i(P). \qquad \blacksquare$$

Part 2, together with part 1, is the source's argument for the uniqueness of equilibrium prices. The source derives $\kappa(0) \gg 0$ from the essentiality of labor; this page assumes it. For Cobb–Douglas technologies with suppliers, $\kappa_i(0) = 0$, and strict subhomogeneity holds for another reason: see [the price operator of a Cobb–Douglas economy](price-operator-of-a-cobb-douglas-economy.md).

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)
- [Fixed points of the price operator](fixed-points-of-the-price-operator.md)

## Proof depends on

- [Fixed points of the price operator](fixed-points-of-the-price-operator.md)
- [The cost function is concave](../../../producer-theory/cost-function/concave-on-cost-fn.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Appendix A, the proof of Theorem 2 (uniqueness of equilibrium prices from the concavity of unit costs in prices and $\kappa(0) \gg 0$, after Kennan (2001)), p. 69.
