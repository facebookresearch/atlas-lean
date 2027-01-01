# Contraction of the quasi-error in adaptive FEM

For every Dörfler marking parameter, the standard adaptive finite element loop for the Poisson problem reduces the sum of the squared energy error and a scaled squared estimator by a fixed factor in every step.

In the setting of [the adaptive loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md), let $\theta \in (0, 1]$ and let $(\mathcal{T}_k, U_k, \mathcal{M}_k)_{k \ge 0}$ be the triangulations, Galerkin solutions and marked sets produced by the loop, where each $\mathcal{M}_k$ is any subset of $\mathcal{T}_k$ with Dörfler's property. Then there are constants $\gamma > 0$ and $\alpha \in (0, 1)$, depending only on $\mathcal{T}_0$, $r$, $b$ and $\theta$, such that for every $k \ge 0$

$$
\|\nabla(u - U_{k+1})\|_{L^2(\Omega)}^2 + \gamma \, \eta_{k+1}^2 \le \alpha^2 \bigl( \|\nabla(u - U_k)\|_{L^2(\Omega)}^2 + \gamma \, \eta_k^2 \bigr).
$$

In particular the quasi-error $\bigl( \|\nabla(u - U_k)\|_{L^2(\Omega)}^2 + \gamma \eta_k^2 \bigr)^{1/2}$ is at most $\alpha^k$ times its value at $k = 0$.

## Depends on

- [Conforming bisection refinements and the adaptive finite element loop for the Poisson problem](conforming-bisection-refinements-and-the-adaptive-loop-for-poisson.md)

## Proof depends on

- [Pythagoras identity for nested Galerkin solutions](pythagoras-identity-for-nested-galerkin-solutions.md)
- [Estimator reduction under refinement by bisection](estimator-reduction-under-bisection-refinement.md)
- [Global upper and lower bounds for the volume-scaled residual estimator](global-bounds-for-the-volume-scaled-residual-estimator.md)

## Remarks

The source's claims beyond the statement above. The theorem lists the dependence of $\gamma$ and $\alpha$ on the shape regularity of $\mathcal{T}_0$, on $b$ and on $\theta$; its proof takes $\gamma$ from the constant of the estimator reduction, which also depends on the polynomial degree. The proof uses only the upper bound of the estimator, the Pythagoras identity, the estimator reduction and Dörfler marking, and neither the lower bound nor marking by oscillation (Remark 4.2). For the choice of parameters made in Remark 4.4 there are constants $c, C > 0$ independent of $\theta$ with $1 - C\theta^4 \le \alpha^2 \le 1 - c\theta^4$. The energy error never increases but need not decrease strictly (it stays the same when $U_{k+1} = U_k$), and the estimator is in general not monotone (§1).

## Sources

- [J. M. Cascon, C. Kreuzer, R. H. Nochetto, and K. G. Siebert, Quasi-optimal convergence rate for an adaptive finite element method, *SIAM J. Numer. Anal.* 46 (2008), 2524–2550](https://doi.org/10.1137/07069047X), §1 (on the behaviour of the two terms), §4, Theorem 4.1 with its proof and Remarks 4.2 and 4.4, and §5.3, inequality (5.13), for the iterated bound, with $A = I$ and $c = 0$.
