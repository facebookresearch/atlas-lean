# Constant-Factor Approximation for Uniform Sparsest Cut

Does there exist a polynomial-time algorithm that approximates uniform sparsest cut in capacitated graphs within a constant factor, or is it NP-hard to approximate within every constant? The best known guarantee is $O(\sqrt{\log n})$, and only the absence of a polynomial-time approximation scheme is known under standard assumptions.

An instance is a finite undirected graph $G=(V,E)$ with $n=|V|\ge2$ and capacities $c:E\to\mathbb{Q}_{\ge0}$. For $\emptyset\ne S\subsetneq V$ let $c(\delta(S))$ be the total capacity of edges with exactly one endpoint in $S$. The uniform sparsest cut value is

$$
\phi(G,c)=\min_{\emptyset\neq S\subsetneq V}\frac{c(\delta(S))}{|S|\,|V\setminus S|}.
$$

An $\alpha$-approximation algorithm outputs, in time polynomial in the input length, a set $S$ with $\emptyset\ne S\subsetneq V$ and $c(\delta(S))/(|S||V\setminus S|)\le\alpha\,\phi(G,c)$ on every instance. The question has two sides:

- Is there a constant $\alpha$ and a polynomial-time (possibly randomized) $\alpha$-approximation algorithm?
- Or is there, for every constant $\alpha$, a reduction showing that $\alpha$-approximation is NP-hard (or hard under another standard assumption)?

## What would settle it

A polynomial-time $O(1)$-approximation algorithm, which by the integrality-gap results below cannot come from the Goemans–Linial semidefinite program alone, would answer the first side. A hardness reduction ruling out every constant factor under a standard assumption would answer the second.

## Status

As of 2026-12-12, Arora, Rao and Vazirani, and Ambühl, Mastrolilli and Svensson, leave the constant-factor approximability of uniform sparsest cut open in the versions cited; this page does not certify its present status. Arora, Rao and Vazirani give an $O(\sqrt{\log n})$-approximation by rounding the Goemans–Linial semidefinite relaxation ([ARV theorem](../../../../Combinatorics/polytopes-simplicial-complexes/lift-and-project-and-rounding-paradigms/arora-rao-vazirani-sparsest-cut-theorem.md)). Ambühl, Mastrolilli and Svensson prove that uniform sparsest cut has no polynomial-time approximation scheme unless NP has randomized subexponential-time algorithms. Kane and Meka prove that the Goemans–Linial relaxation of uniform sparsest cut has integrality gap at least $\exp(\Omega(\sqrt{\log\log n}))$, so that relaxation alone cannot give a constant factor; a stronger gap is stated as a question on [this page](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-partitioning-and-balanced-cuts/uniform-sparsest-cut-goemans-linial-gap.md). The decision version is [NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-partitioning-and-balanced-cuts/uniform-sparsest-cut-np-complete.md).

## Depends on

- [UNIFORM SPARSEST CUT as a decision problem](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-partitioning-and-balanced-cuts/uniform-sparsest-cut-dec.md)

## Proof depends on

None.

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", Journal of the ACM 56(2) (2009), [https://doi.org/10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794).
- C. Ambühl, M. Mastrolilli and O. Svensson, "Inapproximability results for maximum edge biclique, minimum linear arrangement, and sparsest cut", SIAM Journal on Computing 40(2) (2011).
- D. M. Kane and R. Meka, "A PRG for Lipschitz functions of polynomials with applications to sparsest cut", Proceedings of the 45th ACM Symposium on Theory of Computing (STOC 2013), [https://doi.org/10.1145/2488608.2488610](https://doi.org/10.1145/2488608.2488610).
