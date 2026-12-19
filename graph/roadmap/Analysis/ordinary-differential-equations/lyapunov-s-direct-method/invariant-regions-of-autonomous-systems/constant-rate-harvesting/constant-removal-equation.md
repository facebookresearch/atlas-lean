# Logistic equation with a constant removal rate

Let $M>0$ be the carrying capacity without removal and let $k>0$. A scalar logistic model with constant harvesting at rate $h\ge0$ consists of solution and equilibrium predicates.

A trajectory $x:\mathbb{R}\to\mathbb{R}$ is a solution exactly when it is differentiable at every real time $t$ and satisfies the autonomous differential equation

$$x'(t)=kx(t)\bigl(M-x(t)\bigr)-h.$$

For a trajectory $x:\mathbb{R}\to\mathbb{R}$ and $s\in\mathbb{R}$, the equilibrium predicate holds exactly when $x(t)=s$ for every real time $t$ and $ks(M-s)-h=0$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §1.6, pp. 51–52 (autonomous equations, equilibria and logistic growth) and p. 53 (constant harvesting and its equilibrium equation).
