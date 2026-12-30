# Average growth on a compact set extends to a neighbourhood

Let $(\varphi_t)_{t\ge0}$ be a continuous semiflow on a topological space $X$, let $\Psi:X\to\mathbb R$ be continuous, and let $S\subseteq X$ be compact. Suppose that for every $x\in S$ there is a $T>0$ with

$$
\int_0^T\Psi(\varphi_s(x))\,ds>0 .
$$

Then there are an open set $U\supseteq S$, a finite nonempty set $\Theta$ of positive times and a number $\gamma>0$ such that for every $x\in U$ there is a $T\in\Theta$ with

$$
\int_0^T\Psi(\varphi_s(x))\,ds\ge\gamma .
$$

The set $S$ does not have to be invariant, and $X$ does not have to be compact or metrizable.

## Depends on

- [A jointly continuous time action](../../topological-symbolic-dynamics/actions-orbits-and-limit-sets/flows-on-topological-spaces/a-jointly-continuous-time-action.md), for semiflows, with the times $t\ge0$

## Proof depends on

- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Generalized tube lemma for a product of two compact sets](../../../Topology/compactness/generalized-tube-lemma.md), for one neighbourhood of a point of $S$ valid at all times of a compact interval

## Expansion

Compare the statement with the corresponding step in the proof of the cited theorem of Hutson.

## Related topics

- [Average Lyapunov functions for semiflows on compact spaces](average-lyapunov-functions-for-semiflows.md), which uses this for the zero set of a function

## Sources

- V. Hutson, *A theorem on average Liapunov functions*, Monatshefte für Mathematik 98(4) (1984), 267–275, Theorem 2.2, <https://doi.org/10.1007/bf01540776> (not read; unverified): background, for average growth along orbits in a set.
- The statement in this form and its proof are derived here.
