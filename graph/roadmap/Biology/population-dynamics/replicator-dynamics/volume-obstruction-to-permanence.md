# A volume obstruction to the permanence of a replicator equation

Let $n \ge 2$, let $A = (a_{ij})$ be a real $n \times n$ matrix and $S_n = \{x \in \mathbb R^n : x_i \ge 0, \ \sum_i x_i = 1\}$. Suppose that there is a $p \in S_n$ with

$$
\sum_{i=1}^n p_i a_{ij} \le a_{jj} \qquad (j = 1, \dots, n) .
$$

Then the [replicator equation](is-solution.md) $\dot x_i = x_i((Ax)_i - x \cdot Ax)$ on $S_n$ is not permanent: there is no compact set $K$ in the interior of $S_n$ such that every orbit in the interior is in $K$ for all sufficiently large times.

In particular, if all $a_{jj}$ are $0$, then a permanent replicator equation has no $p \in S_n$ with $\sum_i p_i a_{ij} \le 0$ for all $j$.

## Depends on

- [Solution of the replicator equation](is-solution.md)

## Proof depends on

- [Present strategies stay present](pos-of-pos.md)
- [Invariance of the simplex (Hofbauer–Sigmund 1998, §7.1)](mem-simplex.md)
- [Continuous dependence on initial data for a `C¹` field](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-cont-diff-on.md)
- [Global existence of solutions under a linear growth bound](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/global-existence-under-linear-growth.md), for the bounded field in the coordinates $\log(x_i/x_n)$
- [The derivative solves the variational equation](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)
- [Liouville's formula for the principal matrix solution](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)
- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)

## Expansion

A good expansion uses the coordinates $\log(x_i / x_n)$, $i < n$, in the interior of $S_n$, and a measure with density $\prod_i x_i^{-p_i}$ in these coordinates, which the flow does not decrease.

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Sec. 2.5 (not read; unverified), for the definition of permanence.

The statement and its proof are derived here.
