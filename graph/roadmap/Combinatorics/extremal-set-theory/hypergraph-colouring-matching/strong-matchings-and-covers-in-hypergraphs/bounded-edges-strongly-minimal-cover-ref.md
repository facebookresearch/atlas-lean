# Negation of Aharoni's strongly minimal cover conjecture, as a statement

There are a type $V$, a set $E$ of
finite subsets of $V$ (the edges of a hypergraph) and a natural number $k$ such that every edge in
$E$ is nonempty and has at most $k$ elements, but no strongly minimal cover of $E$ exists. Here a
cover of $E$ is a set $X \subseteq V$ that meets every edge in $E$, and a cover $X$ is strongly
minimal if $|X \setminus X'| \le |X' \setminus X|$, as cardinals, for every cover $X'$ of $E$.

Hollom and Randall Shaw write (Section 3.4, read in arXiv:2511.13709): "We now construct a graph with no
strongly minimal vertex-cover. Let $G$ be the graph on vertex set $\mathbb{N}$ with edge set $E$ defined as
follows. $E = \{\{u, v\} \in \mathbb{N}^{(2)} : 2u \le v\}$."

As of 7 December 2026, the Lean statement `boundedEdgesStronglyMinimalCover_refuted` is proved in
this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). L. Hollom and B. Randall Shaw, “Counterexamples to
conjectures on strong maximality and minimality”, Electron. J. Combin. 33(2) (2026), #P2.11,
doi:10.37236/14948, write (abstract): “we construct 3-uniform hypergraphs without strongly maximal
matchings and without strongly minimal covers”.

## Sources

- Open Problem Garden, Strong matchings and covers (node 690; R. Aharoni), http://www.openproblemgarden.org/op/strong_matchings_and_covers; L. Hollom and B. Randall Shaw, Counterexamples to conjectures on strong maximality and minimality, Electron. J. Combin. 33(2) (2026), #P2.11, doi:10.37236/14948; arXiv:2511.13709, Section 3.4 (Strongly minimal vertex-covers), https://doi.org/10.37236/14948.
