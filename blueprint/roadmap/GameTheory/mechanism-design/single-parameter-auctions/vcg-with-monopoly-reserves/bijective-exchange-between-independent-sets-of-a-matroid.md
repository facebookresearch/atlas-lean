# Bijective exchange between independent sets of a matroid

Let $B_1$ and $B_2$ be independent sets of the same size in a matroid. Then there is a bijection $f : B_2 \setminus B_1 \to B_1 \setminus B_2$ such that $B_1 \setminus \{f(i)\} \cup \{i\}$ is independent for every $i \in B_2 \setminus B_1$.

## Depends on

None.

## Proof depends on

- [Rado's theorem on independent transversals, arbitrary ground set](../../../../Combinatorics/matroid-theory/rado-s-theorem-on-independent-transversals/rado-matroidal-marriage.md)

## Expansion

This is Brualdi's bijective basis exchange, applied to the truncation of the restriction of the matroid to $B_1 \cup B_2$ to rank $|B_1|$, in which $B_1$ and $B_2$ are bases. A good expansion proves the basis version with Hall's marriage theorem, the case of [Rado's theorem](../../../../Combinatorics/matroid-theory/rado-s-theorem-on-independent-transversals/rado-matroidal-marriage.md) for the free matroid, on the bipartite graph joining $i \in B_2 \setminus B_1$ to the $e \in B_1 \setminus B_2$ with $B_1 \setminus \{e\} \cup \{i\}$ independent: a set $X \subseteq B_2 \setminus B_1$ with fewer neighbours would give $(B_1 \setminus N(X)) \cup X$ a rank contradiction via the unique circuits of $B_1 + i$. Then it derives the truncation step.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.2, Proposition 3.5 (cited from Schrijver, Combinatorial Optimization, Corollary 39.12a).
