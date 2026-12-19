# Under faithfulness the PC algorithm returns the CPDAG of the true DAG

With a perfect conditional-independence oracle for a law faithful to a DAG, the PC algorithm with its level-by-level schedule returns exactly the completed partially directed graph of the DAG's Markov equivalence class.

**Theorem (correctness of the PC algorithm).** Let $P$ be a law of $(X_v)_{v\in V}$, $V$ finite with $p=|V|\ge2$, that is Markov and faithful to a DAG $D$, and run the PC algorithm with the oracle answering $X_a\perp\!\!\!\perp X_b\mid X_C$ exactly. (i) Start from the complete undirected graph on $V$. For $\ell=0,1,2,\dots$: for each ordered pair $(a,b)$ still adjacent with $|\operatorname{adj}(a)\setminus\{b\}|\ge\ell$, and each $C\subseteq\operatorname{adj}(a)\setminus\{b\}$ with $|C|=\ell$ in turn, test $X_a\perp\!\!\!\perp X_b\mid X_C$; on the first success delete $a-b$ and record $C$ as a separating set. After completing level $\ell$, stop if every ordered pair $(a,b)$ of adjacent vertices satisfies $|\operatorname{adj}(a)\setminus\{b\}|\le\ell$; otherwise continue with level $\ell+1$. Let $m_{\mathrm{reach}}$ be the last level executed. (ii) Orient every unshielded triple $a-c-b$ ($a,b$ non-adjacent) as $a\to c\leftarrow b$ if and only if $c$ is not in the recorded separating set of $\{a,b\}$. (iii) Close under Meek's rules R1–R3. Then the output is the CPDAG (essential graph) of $D$. If $q$ is the maximum number of neighbours of a vertex in $D$, the last executed level $m_{\mathrm{reach}}$ satisfies $m_{\mathrm{reach}}\in\{q-1,q\}$, and the number of conditional-independence tests is at most

$$
p(p-1)\sum_{\ell=0}^{q}\binom{p-2}{\ell}.
$$

## Expansion

Step (i) returns the skeleton of $D$: adjacent vertices are never d-separated, and non-adjacent vertices are d-separated by a subset of the parents of one of them, which remains among the current neighbours when that level is reached. Step (ii) recovers exactly the v-structures because, by faithfulness, $c$ lies in no separating set of $a,b$ iff $a\to c\leftarrow b$. Step (iii) completes the orientation by Meek's completeness theorem for rules R1–R3 (its page is the Meek orientation-rules result of the Markov-equivalence batch, a proof prerequisite to be linked once both batches are assembled). For the empty DAG, all edges are removed at level $0$ and the algorithm stops with $m_{\mathrm{reach}}=0=q$. Each ordered pair tests at most $\binom{p-2}{\ell}$ sets at level $\ell\le q$, giving the count. The skeleton and v-structure steps are already a theorem of the graph for finite laws; this page adds the orientation closure and the test count. A good expansion adds pages for the level schedule, the separating-set lemma and the test-count bound.

## Depends on

- [Skeleton theorem under faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-law-oracle-of-faithful.md)
- [Faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)
- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)

## Proof depends on

- [Skeleton theorem under faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-law-oracle-of-faithful.md)
- [Faithfulness](../the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)
- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)
- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [PC recovers the skeleton and the v-structures](../../../not-yet-classified/pcorientation/pc-skeleton-vstructures-of-faithful.md)

## Sources

- P. Spirtes, C. Glymour, R. Scheines, *Causation, Prediction, and Search (2nd ed.)*, MIT Press, 2000. Section 5.4.2 (the PC algorithm and its correctness theorem). <https://doi.org/10.7551/mitpress/1754.001.0001>
- P. Spirtes, C. Glymour, *An algorithm for fast recovery of sparse causal graphs*, Social Science Computer Review 9(1):62-72, 1991. Sections 3-4. <https://doi.org/10.1177/089443939100900106>
- M. Kalisch, P. Bühlmann, *Estimating high-dimensional directed acyclic graphs with the PC-algorithm*, Journal of Machine Learning Research 8:613-636, 2007. Section 2.2.1, Algorithm 1 (end-of-level stopping rule) and Proposition 1. [https://jmlr.org/papers/v8/kalisch07a.html](https://jmlr.org/papers/v8/kalisch07a.html)
- C. Meek, *Causal inference and causal explanation with background knowledge*, Proceedings of UAI 1995, 1995 (arXiv:1302.4972v1). Theorem 3 (completeness of rules R1-R3). <https://arxiv.org/abs/1302.4972v1>
