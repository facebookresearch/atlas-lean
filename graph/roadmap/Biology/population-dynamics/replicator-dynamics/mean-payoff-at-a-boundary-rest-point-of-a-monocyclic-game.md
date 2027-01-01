# Mean payoff at a boundary rest point of a monocyclic game

Let $n\ge2$ be an integer and read the indices modulo $n$. A real $n\times n$
payoff matrix $A=(a_{ij})$ is monocyclic if $a_{ii}=0$ for every $i$,
$a_{j+1,j}>0$ for every $j$ and all remaining entries are nonpositive.
They may be zero.

Write $S_n=\{x\in\mathbb R^n:x_i\ge0,\ \sum_i x_i=1\}$. The replicator
field for $A$ has coordinates

$$
F_i(x)=x_i\big((Ax)_i-x^{\mathsf T}Ax\big),\qquad
(Ax)_i=\sum_j a_{ij}x_j.
$$

If $A$ is monocyclic and $b\in S_n$ is a rest point on the relative boundary,
meaning $F_i(b)=0$ for every $i$ and $b_j=0$ for at least one $j$, then its
mean payoff satisfies

$$
b^{\mathsf T}Ab=\sum_i b_i(Ab)_i\le0.
$$

This includes pure strategies and the case $n=2$.

## Depends on

- [Probability simplex](../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/the-standard-simplex/nonnegative-coordinates-with-unit-sum.md)
- [Mean fitness](mean-fitness.md) and [rest point of the replicator equation](is-rest-point.md)

## Proof depends on

- [Rest points equalize fitness on their support](is-rest-point-iff-eq-mean-fitness-on-sup.md)

## Expansion

Identify which rows of the payoff matrix can receive a positive contribution
from a strategy in the support of a boundary point.

## Sources

The boundary inequality is derived here.

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Theorem 6 (not read; unverified), for monocyclic matrices.
