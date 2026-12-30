# Property testing in the dense graph model

In the *dense graph model* a graph on vertex set $[n]$ is accessed through an adjacency oracle answering "is $\{u, v\}$ an edge?". A graph property $\Pi$ is a set of graphs closed under isomorphism. The *edit distance* of two graphs on $[n]$ is the number of unordered pairs $\{u, v\}$ of distinct vertices that are an edge of exactly one of them, that is, the number of edge insertions and deletions turning one into the other; counting ordered pairs, the entries of the adjacency matrices, would double it. Counting unordered pairs is this page's convention. A graph $G$ on $[n]$ is *$\varepsilon$-far* from $\Pi$ if every graph in $\Pi$ on $[n]$ has edit distance from $G$ strictly greater than $\varepsilon n^2$; edit distance exactly $\varepsilon n^2$ is not enough. A *one-sided tester* for $\Pi$ with proximity $\varepsilon$ and query complexity $q$ is a randomized oracle algorithm making at most $q$ queries that accepts every $G \in \Pi$ with probability $1$ and rejects every graph $\varepsilon$-far from $\Pi$ with probability at least $2/3$. $\Pi$ is *testable* if $q$ depends only on $\varepsilon$, not on $n$.

## Sources

- O. Goldreich, S. Goldwasser and D. Ron, "Property Testing and Its Connection to Learning and Approximation", Journal of the ACM 45(4), 1998.
- O. Goldreich, "Introduction to Property Testing", Cambridge University Press, 2017.
