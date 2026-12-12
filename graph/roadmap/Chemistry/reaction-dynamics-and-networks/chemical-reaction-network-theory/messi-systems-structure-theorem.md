# Perez Millan–Dickenstein MESSI Systems Structure Theorem

Mass-action systems built from enzyme-substrate or swap modifications with intermediates (MESSI systems) are always conservative, and under structural graph conditions their positive steady states admit explicit toric parametrizations with a sign-vector test for multistationarity.

A MESSI network has its species partitioned as $\mathcal{S}=\mathcal{S}^{(0)}\sqcup\mathcal{S}^{(1)}\sqcup\dots\sqcup\mathcal{S}^{(m)}$ with $m\ge 1$, where $\mathcal{S}^{(0)}$ consists of intermediate species and $\mathcal{S}^{(1)},\dots,\mathcal{S}^{(m)}$ of core species. Intermediate complexes consist of a single intermediate species; core complexes are either a single core species or a sum $X_i+X_j$ with $X_i\in\mathcal{S}^{(\alpha)}$ and $X_j\in\mathcal{S}^{(\beta)}$ for $\alpha\neq\beta$. Reactions go from core complexes to intermediate complexes, between intermediate complexes, from intermediate to core complexes, or between core complexes in the restricted forms $X_i\to X_k$ and $X_i+X_j\to X_k+X_l$ with $X_i,X_k\in\mathcal{S}^{(\alpha)}$ and $X_j,X_l\in\mathcal{S}^{(\beta)}$; every intermediate is reached from some core complex and reaches some core complex, and the source imposes compatibility conditions ensuring that each intermediate represents at most one species of each $\mathcal{S}^{(\alpha)}$. The system evolves by mass-action kinetics with positive rate constants.

**Theorem.** (i) Every MESSI system is conservative: for each $\alpha=1,\dots,m$ the total amount $T_\alpha$ of the species of $\mathcal{S}^{(\alpha)}$, including the copies represented in intermediates, is a linear first integral with nonnegative coefficients, and the sum of these first integrals has positive coefficients on all species, so every stoichiometric compatibility class is compact. (ii) At steady state each intermediate concentration equals a sum of monomials of degree one or two in the core species with coefficients rational in the rate constants, which eliminates the intermediates. (iii) If the digraph on the core species obtained after this elimination satisfies the structural condition of the source for toric MESSI systems, then the positive steady states are parametrized by monomials, forming a toric set $\{x^{*}\circ e^{w}:w\in L^{\perp}\}$ for an explicitly given subspace $L$, and the system admits two positive steady states in one compatibility class for some rate constants if and only if $\sigma(S)\cap\sigma(L^{\perp})\neq\{0\}$, where $S$ is the stoichiometric subspace and $\sigma$ the sign vector. (iv) Under a further graph condition of the source, no stoichiometric compatibility class that meets the positive orthant contains a boundary steady state, and the system is persistent.

## Context

MESSI systems include multisite phosphorylation cascades, two-component systems and other signaling motifs; the structure theorem explains, by one framework, why these networks have compact classes, explicit steady states and decidable multistationarity.

## Depends on

None.

## Proof depends on

None.

## Expansion

Conservativity follows by counting, for each $\alpha$, the core species of $\mathcal{S}^{(\alpha)}$ and the intermediates that contain one of them, and checking that every allowed reaction preserves this count. Elimination of intermediates uses that the intermediate subnetwork is linear in the intermediate concentrations with inputs from core complexes, so its steady states are given by the matrix-tree theorem as rational multiples of the incoming core monomials. Under the toric condition the reduced steady-state equations become binomial, which gives the monomial parametrization and, by the same sign-vector argument as for toric steady states, the multistationarity criterion; the persistence statement follows from a siphon analysis on the associated graphs. Needed sub-lemmas: the precise MESSI axioms and the associated digraphs of the source, the matrix-tree theorem for linear elimination, binomiality after elimination, and the siphon characterization of boundary steady states.

## Sources

- M. Perez Millan and A. Dickenstein, The structure of MESSI biological systems, SIAM J. Appl. Dyn. Syst. 17 (2018) 1650–1682, [doi:10.1137/17M1113722](https://doi.org/10.1137/17M1113722)
