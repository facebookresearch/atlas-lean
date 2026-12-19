# Query complexity of one-sided testing of triangle-freeness in dense graphs

What is the query complexity of the best one-sided tester for triangle-freeness in the dense graph model? The known lower bound is $(1/\varepsilon)^{\Omega(\log(1/\varepsilon))}$, while the best upper bound, from the triangle removal lemma, is a tower of twos of height $O(\log(1/\varepsilon))$.

In the [dense graph model](../dense-graph-property-testing-model.md), an $n$-vertex graph is accessed through adjacency queries, and a graph is $\varepsilon$-far from triangle-free if more than $\varepsilon n^2$ vertex pairs must be changed to make it triangle-free. Let $q(\varepsilon)$ be the least number $q$ such that, for all $n$, some one-sided tester with $q$ queries accepts every triangle-free graph with probability $1$ and rejects every graph $\varepsilon$-far from triangle-free with probability at least $2/3$. Let $T(1) = 2$ and $T(i + 1) = 2^{T(i)}$. Known results give constants $c, C > 0$ with

$$
\Big(\frac{c}{\varepsilon}\Big)^{c \log(1/\varepsilon)} \le q(\varepsilon) \le T\big(C \log(1/\varepsilon)\big)
$$

for all sufficiently small $\varepsilon > 0$. The question is to determine the growth of $q(\varepsilon)$; in particular, whether $q(\varepsilon) \le (1/\varepsilon)^{O(\log(1/\varepsilon))}$, or whether $q(\varepsilon)$ grows faster than every fixed-height tower of exponentials in $1/\varepsilon$.

## What would settle it

An upper bound $q(\varepsilon) \le 2^{\mathrm{poly}(\log(1/\varepsilon))}$, or more generally any bound below a tower of every fixed height, would come from a corresponding quantitative improvement of the triangle removal lemma. A lower bound of tower type would come from new constructions of graphs that are $\varepsilon$-far from triangle-free yet contain few triangles.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Testability with query complexity depending only on $\varepsilon$ follows from the triangle removal lemma ([triangle-freeness is testable](../triangle-freeness-is-testable.md)). Alon shows that one-sided testing of $H$-freeness has polynomial query complexity in $1/\varepsilon$ exactly when $H$ is bipartite, and for triangles derives the lower bound above from Behrend-type constructions of sets without three-term arithmetic progressions. Fox's proof of the removal lemma gives the tower of height $O(\log(1/\varepsilon))$, improving the earlier bounds of tower height polynomial in $1/\varepsilon$.

## Depends on

- [Property testing in the dense graph model](../dense-graph-property-testing-model.md)

## Proof depends on

None.

## Sources

- N. Alon, "Testing subgraphs in large graphs", Random Structures & Algorithms 21 (2002), [paper](https://www.cs.tau.ac.il/~nogaa/PDFS/testsub2.pdf).
- J. Fox, "A new proof of the graph removal lemma", Annals of Mathematics 174 (2011), DOI 10.4007/annals.2011.174.1.17.
- D. Conlon, J. Fox, "Graph removal lemmas", Surveys in Combinatorics 2013, Cambridge University Press.
