# Keener's propagation-failure theorem for coupled discrete excitable cells

In a chain of discretely coupled excitable cells, fronts are pinned whenever gap-junction coupling is below a positive threshold, unlike the continuous cable, where a bistable front always moves when the two stable states have unequal energy.

Let $f$ be a smooth bistable function with simple zeros $0<a<1$, $f'(0)<0$, $f'(1)<0$, $f'(a)>0$, and for $d>0$ consider $\dot u_n=d\,(u_{n+1}-2u_n+u_{n-1})+f(u_n)$, $n\in\mathbb{Z}$. A front is a solution $u_n(t)=U(n-ct)$ with $U$ increasing, $U(-\infty)=0$ and $U(+\infty)=1$.

**Theorem (Keener, 1987).** Under the hypotheses above there is $d^*>0$ such that for every $0<d<d^*$ the system has a stationary front ($c=0$), so propagation fails. For a travelling front with $c\ne0$ and $U$ of class $C^1$,

$$
-c\int_{\mathbb R}U'(\xi)^2\,d\xi=\int_0^1f(u)\,du ,
$$

so when $\int_0^1f>0$ any travelling front has $c<0$ and state $1$ invades state $0$; for all sufficiently large $d$ such travelling fronts exist whenever $\int_0^1f\ne0$.

## Depends on

None.

## Proof depends on

- [Threshold for pulse initiation in excitable media](../../../pattern-formation/threshold-for-pulse-initiation-in-excitable-media.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lattice differential equation for excitable cells coupled through gap-junction resistances
2. Construction of stationary monotone fronts for weak coupling by continuation from the uncoupled equilibria
3. Travelling fronts for strong coupling and the sign of their speed from the energy identity in the stated orientation

## Sources

- [J. P. Keener, *Propagation and its failure in coupled systems of discrete excitable cells*, SIAM J. Appl. Math. 47 (1987), 556-572](https://doi.org/10.1137/0147038)
