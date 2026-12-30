# Packing smooth conductivities in the uniform norm

Let $d\ge 2$ and $m\ge 1$ be integers and let $B=B(0,1)\subset\mathbb R^d$ be the open unit ball. Use the maximum of the uniform norms of all partial derivatives of orders $0$ through $m$ as the $C^m(\overline B)$ norm.

There are constants $c,M>0$ and $0<\varepsilon_0\le 1/2$, depending only on $d,m$, such that for every $0<\varepsilon<\varepsilon_0$ there is a finite set $P_\varepsilon$ of real conductivities $\gamma\in C^\infty(\overline B)$ with

$$
|P_\varepsilon|\ge \exp(c\varepsilon^{-d/m}).
$$

Every $\gamma\in P_\varepsilon$ satisfies

$$
\gamma=1\text{ on }\overline B\setminus B(0,1/2),\qquad
1/2\le\gamma\le 2,\qquad
\|\gamma-1\|_{L^\infty(B)}\le\varepsilon,\qquad
\|\gamma\|_{C^m(\overline B)}\le M.
$$

For any distinct $\gamma,\widetilde\gamma\in P_\varepsilon$,

$$
\|\gamma-\widetilde\gamma\|_{L^\infty(B)}\ge\varepsilon.
$$

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Essential supremum of a function](../../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)
- [Non-strictly separated sets](../../../../../Topology/general-topology/is-separated.md)

## Proof depends on

- [A smooth compactly supported cutoff](../../../../calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md)
- [Regularity of a composite](../../../../calculus-in-normed-spaces/smooth-maps/composition-of-smooth-maps/regularity-of-a-composite.md)
- [The powerset of a finite set is finite](../../../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/the-powerset-of-a-finite-set-is-finite/the-powerset-of-a-finite-set-is-finite.md)

## Sources

- A. Rüland and M. Salo, [*Exponential instability in the fractional Calderón problem*](https://arxiv.org/pdf/1711.04799v1#page=11), Inverse Problems 34 (2018), 045003, arXiv:1711.04799v1, Lemma 3.4 and its smooth bump construction, p. 11. The function class here is scaled to the half-ball and translated by the constant $1$.
