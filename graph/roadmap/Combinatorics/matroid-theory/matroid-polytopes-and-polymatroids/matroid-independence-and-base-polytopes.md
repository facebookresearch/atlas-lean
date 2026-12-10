# Matroid independence and base polytopes

For a finite matroid $M = (E, \mathcal{I})$, the matroid independence polytope is the convex hull in $\mathbb{R}^E$ of the incidence vectors of all independent sets, and the matroid base polytope is the convex hull of the incidence vectors of all bases.

Let $M = (E, \mathcal{I})$ be a matroid on a finite ground set $E$ with rank function $r_M : 2^E \to \mathbb{Z}_{\ge 0}$, where $r_M(S) = \max \{ |I| : I \subseteq S,\; I \in \mathcal{I} \}$. For any $S \subseteq E$, let $\chi^S \in \{0, 1\}^E$ denote its incidence vector.

1. The **matroid independence polytope** (or **matroid polytope**) of $M$ is

$$
P(M) = \operatorname{conv} \{ \chi^I : I \in \mathcal{I} \} \subseteq [0, 1]^E.
$$

2. The **matroid base polytope** of $M$ is

$$
B(M) = \operatorname{conv} \{ \chi^B : B \text{ is a base of } M \} = P(M) \cap \{ x \in \mathbb{R}^E : x(E) = r_M(E) \},
$$

where $x(S) = \sum_{e \in S} x_e$ for $S \subseteq E$. Every point $x \in P(M)$ automatically satisfies $x \ge 0$ and $x(S) \le r_M(S)$ for all $S \subseteq E$.

## Depends on

- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 69–87 (reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, 11–26), <https://doi.org/10.1007/3-540-36478-1_2>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, §40.2, pp. 685–688, <https://link.springer.com/book/9783540443896>
