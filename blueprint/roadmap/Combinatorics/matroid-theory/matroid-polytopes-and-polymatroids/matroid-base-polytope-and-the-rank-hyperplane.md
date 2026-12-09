# Matroid base polytope and the rank hyperplane

This page is about the convex hull of the incidence vectors of the bases of a finite matroid. It asks how that polytope sits inside the matroid independence polytope.

Let $M = (E, \mathcal{I})$ be a matroid on a finite ground set $E$ with rank function $r_M : 2^E \to \mathbb{Z}_{\ge 0}$, where $r_M(S) = \max \{ |I| : I \subseteq S,\; I \in \mathcal{I} \}$. A base of $M$ is an inclusion-maximal independent set. For any $S \subseteq E$, let $\chi^S \in \{0, 1\}^E$ denote its incidence vector. For $x \in \mathbb{R}^E$, let $x(S) = \sum_{e \in S} x_e$ for $S \subseteq E$. Here $\operatorname{conv}$ denotes the convex hull in $\mathbb{R}^E$. The matroid independence polytope is $P(M) = \operatorname{conv} \{ \chi^I : I \in \mathcal{I} \}$.

**Theorem.** The **matroid base polytope** of $M$ is
$$
B(M) = \operatorname{conv} \{ \chi^B : B \text{ is a base of } M \} = P(M) \cap \{ x \in \mathbb{R}^E : x(E) = r_M(E) \}.
$$

## Depends on

- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)
- [Matroid independence polytope](matroid-independence-polytope.md)

## Proof depends on

None.

## Sources

- J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 69–87 (reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, 11–26), <https://doi.org/10.1007/3-540-36478-1_2>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, §40.2, pp. 685–688, <https://link.springer.com/book/9783540443896>
