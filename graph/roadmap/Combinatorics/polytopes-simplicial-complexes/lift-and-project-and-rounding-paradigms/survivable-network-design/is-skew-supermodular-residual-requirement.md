# Residual requirements stay skew-supermodular

Let $V$ be a finite set, let $E$ be a finite set and let $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps. They give an undirected multigraph on $V$ in which the edge $e$ joins $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$; loops and parallel edges are allowed. For a set $S \subseteq V$, the [cut](../../../../GraphTheory/graph-families-and-operations/finite-multigraphs/cut.md) $\delta(S)$ is the set of edges with exactly one endpoint in $S$, so it contains no loop.

If $f : 2^V \to \mathbb{Z}$ is [skew-supermodular](is-skew-supermodular.md) and $F$ is a finite multiset of edges, then the [residual requirement](residual-requirement.md)

$$
f_F(S) = f(S) - |F \cap \delta(S)|,
$$

which counts the elements of $F$ in $\delta(S)$ with multiplicity, is skew-supermodular too.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, <https://www.designofapproxalgs.com/book.pdf>, §11.3, Lemma 11.23 (pp. 299–300), for sets $F \subseteq E$ of edges (not read; unverified)
