# Evaluation is $\mathrm{W}[1]$-hard for classes of conjunctive queries whose cores have unbounded treewidth

Let $\mathcal C$ be a recursively enumerable class of Boolean conjunctive queries such that the arities of the relation names mentioned by the queries in $\mathcal C$ are bounded, and let $\mathcal C_{\mathrm{core}}$ be the class of the cores of the queries in $\mathcal C$. Suppose that $\mathcal C_{\mathrm{core}}$ does not have bounded treewidth: for every $w \in \mathbb N$ some query in $\mathcal C_{\mathrm{core}}$ has treewidth greater than $w$.

Let p-$\mathcal C$-Evaluation be the parameterized problem whose input is a query $q \in \mathcal C$ and a database $D$, whose question is whether $q(D)$ is true, and whose parameter is the size $\lVert q \rVert$ of $q$. Then the parameterized $k$-Clique problem FPT-reduces to p-$\mathcal C$-Evaluation; hence p-$\mathcal C$-Evaluation is $\mathrm{W}[1]$-hard under FPT-reductions.

## Depends on

- [Treewidth of a conjunctive query](treewidth-of-a-conjunctive-query.md)
- [Minimizations and cores of conjunctive queries](../conjunctive-queries/cores-and-minimization/minimizations-and-cores-of-conjunctive-queries.md)
- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Parameterized problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/param-problem.md)
- [FPT-reductions](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fptreduces.md)
- [Parameterized Clique](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/clique-param.md)
- [The level $\mathrm{W}(t)$ of the W-hierarchy](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/wlevel.md)

## Proof depends on

- [A core holds in the clique-encoding database exactly when the graph has a k-clique](clique-encoding-database-is-correct.md)
- [Database encoding k-Clique along a grid minor of a query](clique-encoding-database-along-a-grid-minor.md)
- [Every conjunctive query has a core, and every core is a minimization](../conjunctive-queries/cores-and-minimization/every-conjunctive-query-has-a-core-and-cores-are-minimizations.md)
- [Minimizations of a conjunctive query are isomorphic](../conjunctive-queries/cores-and-minimization/minimizations-of-a-conjunctive-query-are-isomorphic.md)
- [Nonempty minors of connected graphs have onto minor maps](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/connected-minors-have-onto-minor-maps.md)
- [Grid theorem (Robertson–Seymour)](../../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-grid-minor-of-not-has-treewidth-a.md)
- [Transitivity of the graph minor relation](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/trans.md)
- [FPT-reductions compose](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt-reductions-compose.md)
- [Parameterized complexity: FPT and $\mathrm{W}\lbrack 1\rbrack$-completeness of Clique](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/parameterized-clique-w1-complete.md)

## Expansion

- The clique encoding and its correctness for queries with constants, with a settling source.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 12.1 (p. 93), which allows constants in conjunctive queries, and Theorem 23.2 with the overall idea behind its hardness direction (pp. 193–196).
- M. Grohe, "The complexity of homomorphism and constraint satisfaction problems seen from the other side", *Journal of the ACM* 54(1), Article 1, 2007; author's copy dated 8 September 2006, archived at <https://web.archive.org/web/20070621145327/http://www2.informatik.hu-berlin.de/~grohe/pub/gro07.pdf>, Theorem 9 and its proof (numbering of the author's copy).
