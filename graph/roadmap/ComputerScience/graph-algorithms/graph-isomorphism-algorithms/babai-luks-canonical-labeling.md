# Babai–Luks canonical labeling in moderately exponential time

Babai and Luks compute canonical forms of graphs, a labeling that sends isomorphic graphs to identical ones, in moderately exponential time $\exp(O(\sqrt{n \log n}))$ for $n$-vertex graphs; in particular graph isomorphism is decidable within that bound.

**Theorem (Babai and Luks, 1983).** For $n \ge 2$ let $\mathcal{G}_n$ be the set of simple undirected graphs with vertex set $\{1, \dots, n\}$. A *canonical form* is a map $\mathrm{CF} \colon \mathcal{G}_n \to \mathcal{G}_n$ such that $\mathrm{CF}(G)$ is isomorphic to $G$ for every $G$, and $\mathrm{CF}(G) = \mathrm{CF}(H)$ whenever $G$ and $H$ are isomorphic. There are a canonical form and a deterministic algorithm computing it, together with an isomorphism from $G$ onto $\mathrm{CF}(G)$ (a canonical labeling), in time

$$
\exp\big(O(\sqrt{n \log n})\big).
$$

Consequently, whether two $n$-vertex graphs are isomorphic can be decided in the same time bound, by comparing their canonical forms.

## Expansion

The proof combines two ingredients. First, a combinatorial reduction going back to Zemlyachenko: after individualizing $O(\sqrt{n/\log n})$ vertices (all choices being tried, which gives $n^{O(\sqrt{n/\log n})} = \exp(O(\sqrt{n\log n}))$ branches) and refining, the colored graph has small color-degree, so that the remaining problem has the shape handled by bounded-degree methods with degree parameter $O(\sqrt{n/\log n})$. Second, a canonical version of Luks' group-theoretic algorithm for bounded-degree graphs, extended by Babai and Luks from isomorphism testing to canonical labeling of objects acted on by groups whose composition factors are restricted, which handles the resulting structures within the stated time. Canonicity requires that every choice be made in an isomorphism-invariant way, which the authors achieve by taking the lexicographically least result over all branches.

A formalization needs the definition of canonical forms and labelings, the individualization–refinement lemma, the canonical string-labeling algorithm for groups with restricted composition factors, and the branch counting.

Key unstated prerequisites needed before this node is ready for formalization:

- Canonical forms versus isomorphism testing: a canonical form computable in time $T$ decides isomorphism in time $O(T)$ plus comparison.
- Color refinement and individualization, with Zemlyachenko's lemma bounding how many individualized vertices force a graph of small color-degree.
- Luks' reduction of bounded-degree graph isomorphism to the color-automorphism problem for groups whose composition factors are subgroups of $S_d$, in its canonical form.
- Lexicographic minimization over invariantly defined branches as a source of canonicity.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Babai and E. M. Luks, "Canonical labeling of graphs", Proceedings of the 15th Annual ACM Symposium on Theory of Computing (STOC 1983), 171–183, [https://doi.org/10.1145/800061.808746](https://doi.org/10.1145/800061.808746) (main result on canonical labeling of general graphs in time $\exp(O(\sqrt{n \log n}))$).
