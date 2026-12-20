# Constructing tree decompositions of bounded-treewidth conjunctive queries

Fix an integer $k \ge 1$. There is a deterministic algorithm, in the random-access machine cost model, that given a conjunctive query $q = \mathrm{Answer}(\bar x) \mathrel{:-} R_1(\bar u_1), \dots, R_n(\bar u_n)$ (with $n \ge 1$) in $\mathrm{TW}(k)$ (that is, whose [Gaifman graph $G_q$ has treewidth at most $k$](treewidth-of-a-conjunctive-query.md)), constructs a [tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md) $(T, \chi)$ of $G_q$ of [width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-width-at-most.md) with $T = (V_T, E_T)$ in time $O(\lVert q \rVert^2)$, where the hidden constant depends on $k$ and $\lVert q \rVert$ is the syntactic size of $q$ under the conventions $\lVert \emptyset \rVert = \lVert () \rVert = 1$ and $\lVert u \rVert = 1$ for every variable or constant $u$. In particular, the constructed tree $T$ has size $\lVert T \rVert = O(\lVert q \rVert^2)$.

When $q$ has no existential variables (every variable occurring in the body also occurs in $\bar x$, or every body term is a constant), $G_q$ is the empty graph, which satisfies [tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md) (treewidth $-1 \le k$), and a single-node tree with empty bag is a valid tree-decomposition of width $-1 \le k$.

## Depends on

- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Treewidth of a conjunctive query](treewidth-of-a-conjunctive-query.md)
- [Tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-width-at-most.md)
- [Tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Proof depends on

- [Bodlaender's linear-time FPT algorithm for treewidth](../../../../TheoryOfComputation/fine-grained-complexity/parameterized-treewidth-and-kernelization/bodlaender-linear-time-treewidth.md)

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Chapter 2 (cost model and size conventions, pp. 18-19), Proposition 21.10 (p. 180), output size bound $\lVert T \rVert = O(\lVert q \rVert^2)$ in the proof of Theorem 21.11 (p. 181), and Bibliographic Comments (p. 247).
- C. Chekuri and A. Rajaraman, "Conjunctive query containment revisited", *Theoretical Computer Science* 239(2):211-229, 2000, <https://doi.org/10.1016/S0304-3975(99)00220-0> (read via <https://www.cs.ox.ac.uk/files/1030/qw.pdf>), Section 3.3, Theorem 1 (p. 218), stating Bodlaender's linear-time algorithm constructing a tree-decomposition of width at most $k$ for fixed $k$.
- H. L. Bodlaender, "A linear time algorithm for finding tree-decompositions of small treewidth", Technical Report RUU-CS-92-27, Utrecht University, September 1992, <https://dspace.library.uu.nl/handle/1874/16670>, Theorem 1.1 (p. 3); journal version in *SIAM Journal on Computing* 25(6):1305-1317, 1996, DOI `10.1137/S0097539793251219` (not read; unverified).
