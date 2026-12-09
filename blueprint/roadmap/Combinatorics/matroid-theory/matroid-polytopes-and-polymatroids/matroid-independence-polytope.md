# Matroid independence polytope

This page defines the polytope in $\mathbb{R}^E$ that a finite matroid gives through the incidence vectors of its independent sets.

Let $M = (E, \mathcal{I})$ be a matroid on a finite ground set $E$, with family $\mathcal{I}$ of independent sets. For any $S \subseteq E$, let $\chi^S \in \{0, 1\}^E$ denote its incidence vector. Here $\operatorname{conv}$ denotes the convex hull in $\mathbb{R}^E$.

**Definition.** The **matroid independence polytope** (or **matroid polytope**) of $M$ is
$$
P(M) = \operatorname{conv} \{ \chi^I : I \in \mathcal{I} \} \subseteq [0, 1]^E.
$$

## Depends on

- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 69–87 (reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, 11–26), <https://doi.org/10.1007/3-540-36478-1_2>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, §40.2, pp. 685–688, <https://link.springer.com/book/9783540443896>
