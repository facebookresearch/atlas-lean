# Conjunctive queries of bounded treewidth are evaluable in polynomial time

Fix an integer $k \ge 1$. $\mathrm{TW}(k)$-Evaluation, the problem of deciding, given a conjunctive query $q(\bar x) = \mathrm{Answer}(\bar x) \mathrel{:-} R_1(\bar u_1), \dots, R_n(\bar u_n)$ (with $n \ge 1$) of [treewidth at most $k$](treewidth-of-a-conjunctive-query.md), a database $D$, and a tuple $\bar a$ over $\mathrm{Const}$ of the same arity as $\bar x$, whether $\bar a \in q(D)$, can be solved on a random-access machine in time

$$O\big(\lVert D \rVert^{k+1} \cdot (\lVert q \rVert + \lVert \bar a \rVert)^4 \cdot (\log \lVert D \rVert + \log \lVert q \rVert + \log \lVert \bar a \rVert)\big),$$

where the hidden constant depends on $k$, sizes follow the conventions $\lVert \emptyset \rVert = \lVert () \rVert = 1$ and $\lVert u \rVert = 1$ for every variable or constant $u$, and the logarithmic factor is understood asymptotically (at least $1$ on trivial inputs).

The input consists of $(q, D, \bar a)$ alone, without a tree-decomposition supplied. For a Boolean conjunctive query ($\bar x$ and $\bar a$ empty), the problem is to decide whether $q(D)$ holds, in time $O\big(\lVert D \rVert^{k+1} \cdot \lVert q \rVert^4 \cdot (\log \lVert D \rVert + \log \lVert q \rVert)\big)$. Under the standard evaluation semantics, repeated variables are permitted in the head tuple $\bar x$; a candidate tuple $\bar a$ assigning distinct constants to two positions holding the same head variable is not in $q(D)$.

## Depends on

- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Treewidth of a conjunctive query](treewidth-of-a-conjunctive-query.md)

## Proof depends on

- [Constructing tree decompositions of bounded-treewidth conjunctive queries](constructing-tree-decompositions-of-bounded-treewidth-cqs.md)
- [Acyclic guard reduction from a tree decomposition](acyclic-guard-reduction-from-a-tree-decomposition.md)
- [Yannakakis' algorithm for acyclic join queries](../join-processing/yannakakis-algorithm-for-acyclic-join-queries.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Chapter 2 (cost model and size conventions, pp. 18-19), Definitions 12.1 and 12.3 and Example 12.8 (pp. 93-95, 98), Theorem 19.3 (p. 163), Proposition 21.10 (p. 180) and Theorem 21.11 with its proof (pp. 180-182).
- M. Grohe, "The complexity of homomorphism and constraint satisfaction problems seen from the other side", *Journal of the ACM* 54(1), Article 1, 2007; read in the author's copy dated 8 September 2006, archived at <https://web.archive.org/web/20070621145327/http://www2.informatik.hu-berlin.de/~grohe/pub/gro07.pdf>, Section 1 (p. 2) and Section 3, Theorem 8 (pp. 7-8) (polynomial-time solvability of the homomorphism problem for relational structures of bounded treewidth via existential pebble games).
