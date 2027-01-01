# Residual requirement of an edge multiset

Let $V$ be a set, let $E$ be a finite set and let $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps. They give an undirected multigraph on $V$ in which the edge $e$ joins $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$; loops and parallel edges are allowed. For a finite set $S \subseteq V$, the [cut](../../../../GraphTheory/graph-families-and-operations/finite-multigraphs/cut.md) $\delta(S)$ is the set of edges with exactly one endpoint in $S$, so it contains no loop.

Let $f$ assign an integer $f(S)$ to each finite set $S \subseteq V$, and let $F$ be a finite multiset of edges. The *residual requirement* is the function

$$
f_F(S) = f(S) - |F \cap \delta(S)|
$$

on finite sets $S \subseteq V$, where $|F \cap \delta(S)|$ is the number of elements of $F$ that lie in $\delta(S)$, counted with multiplicity. Its values may be negative.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, <https://www.designofapproxalgs.com/book.pdf>, §11.3, Algorithm 11.4 and Lemma 11.23 (p. 299), for sets $F \subseteq E$ of edges (not read; unverified)
