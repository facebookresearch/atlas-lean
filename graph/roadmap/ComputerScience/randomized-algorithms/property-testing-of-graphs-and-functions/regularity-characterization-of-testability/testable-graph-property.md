# Testable graph properties (two-sided error)

Work in the dense graph model of the linked page: an input is a simple graph $G$ on $n$ vertices, a tester knows $n$ and asks an oracle whether given pairs of vertices are adjacent, and a graph property $\mathcal P$ is a set of graphs closed under isomorphism.

Let $\varepsilon$ be a real number. An $n$-vertex graph $G$ is *$\varepsilon$-far* from satisfying $\mathcal P$ if every $n$-vertex graph on the vertex set of $G$ that satisfies $\mathcal P$ differs from $G$ in at least $\varepsilon n^2$ vertex pairs (one must add or delete at least $\varepsilon n^2$ edges of $G$ to reach $\mathcal P$). It is *$\varepsilon$-close* to satisfying $\mathcal P$ if some $n$-vertex graph on its vertex set that satisfies $\mathcal P$ differs from $G$ in at most $\varepsilon n^2$ vertex pairs. So for $\varepsilon \le 0$ every graph is $\varepsilon$-far from every property, and when no $n$-vertex graph satisfies $\mathcal P$, every $n$-vertex graph is $\varepsilon$-far from $\mathcal P$ for every $\varepsilon$ and close to it for none. The normalization is by $n^2$, not by $\binom{n}{2}$, and a graph that needs exactly $\varepsilon n^2$ changes is both $\varepsilon$-far and $\varepsilon$-close.

The property $\mathcal P$ is *testable* if there is a function $q$ from the positive reals to the natural numbers such that for every $n \ge 1$ and every real $\varepsilon > 0$ there is a randomized algorithm $T_{n, \varepsilon}$ that, given adjacency queries to an $n$-vertex graph $G$, makes at most $q(\varepsilon)$ queries, a bound that does not depend on $n$, and

- accepts with probability at least $2/3$ every $G$ that satisfies $\mathcal P$;
- rejects with probability at least $2/3$ every $G$ that is $\varepsilon$-far from satisfying $\mathcal P$.

Testers are nonuniform: $T_{n, \varepsilon}$ may depend on $n$ and $\varepsilon$ in any way, and nothing requires it to be computed from them. The error is two-sided: a graph in $\mathcal P$ may be rejected with positive probability. The tester may choose each query from the answers to the earlier ones (it may be adaptive). The linked model page defines one-sided testers, which accept every graph in $\mathcal P$ with probability $1$, and measures farness with "more than $\varepsilon n^2$" pairs; this page follows the source below, which uses "at least".

## Depends on

- [Property testing in the dense graph model](../dense-graph-property-testing-model.md): the adjacency oracle and graph properties.

## Proof depends on

None.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Section 1.1 (farness by at least $\varepsilon n^2$ added or deleted edges, the adjacency oracle, the tester's knowledge of $n$, success probability $2/3$, one-sided and two-sided error) and Definition 1.1 (testable), with footnote 2 (adaptive testers allowed). The source uses "$\varepsilon$-close" without a separate definition; the meaning above is the one its proof of Corollary 3.8 uses (at most $\varepsilon n^2$ edge modifications). Reading "every graph satisfying $\mathcal P$" literally, so that a property with no $n$-vertex graph makes every $n$-vertex graph far, is this page's convention. The nonuniform reading of testers is also this page's convention. Definition 1.1 speaks of one algorithm, which by Section 1.1 knows $n$, and footnote 1 says this knowledge is assumed to avoid issues about the computability of the query complexity, citing N. Alon and A. Shapira, *A separation theorem in property testing*, which its references list as to appear in *Combinatorica* (not read; unverified). The source's proofs, however, work with a tester for each number of vertices: Lemma 4.2 starts from a property tested on $n$-vertex graphs with $q(\varepsilon, n)$ queries, the proof of Lemma 4.1 fixes $n$ and $\delta$, and the proof of Theorem 2 fixes $n$ and $\varepsilon$ and builds the tester from a family of instances that may depend on $n$ in any way (Definition 2.6 and its footnote 3).
