# Negation of Stanley's interval-decomposition conjecture for complexes with acyclic links, as a statement

It is
not true that for every integer $k \ge 1$ and every finite simplicial complex $K$ on the vertex set
$\mathbb{N}$ (a finite family of finite subsets of $\mathbb{N}$ closed under taking subsets) such
that the link $\mathrm{lk}_K(F) = \{G \in K : G \cap F = \emptyset,\ G \cup F \in K\}$ of every
face $F \in K$ with fewer than $k$ vertices is acyclic over $\mathbb{Q}$ (all of its reduced
rational homology vanishes), there are a family $B$ of finite subsets of $\mathbb{N}$, closed under
taking subsets, and faces $\mathrm{top}(F) \in K$ for $F \in B$ with $F \subseteq \mathrm{top}(F)$
and $|\mathrm{top}(F)| = |F| + k$, such that every face of $K$ lies in the interval
$[F, \mathrm{top}(F)]$ for exactly one $F \in B$.

Doolittle and Goeckner constructed a complex with $k = 2$ (a $2$-fold acyclic complex) that cannot
be partitioned into intervals $[F, F']$ with $|F'| = |F| + 2$ at all; the case $k = 1$ is
Stanley's theorem.

As of 7 December 2026, the Lean statement `acyclicLinksIntervalDecomposition_refuted` is proved in
this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). J. Doolittle and B. Goeckner, Resolving Stanley's
conjecture on k-fold acyclic complexes, Combinatorial Theory 1 (2021), doi 10.5070/C61055379, write
in the abstract of arXiv:1811.08518v3: "Stanley further conjectured that complexes with a higher
notion of acyclicity could be decomposed in a similar way using boolean intervals of higher rank. We
provide an explicit counterexample to this conjecture."

## Sources

- R. P. Stanley, Positivity Problems and Conjectures in Algebraic Combinatorics (1999), Problem 5 (interval decompositions of complexes with acyclic links); J. Doolittle and B. Goeckner, Resolving Stanley's conjecture on k-fold acyclic complexes, FPSAC 2019 (Sém. Lothar. Combin. 82B, Article 46), arXiv:1811.08518, §3: Theorem 3.2 (gluing N copies of Δ along Γ preserves k-fold acyclicity and non-decomposability for N > ℓ/2^k) with Theorem 3.4 (Φ = (Δ, Γ) is not rank 2 boolean decomposable); "Ω₁₇ is a counterexample to Conjecture 1.3" (Stanley's Conjecture 2.4 = Problem 5 of the 1999 list, k = 2), https://arxiv.org/abs/1811.08518.
