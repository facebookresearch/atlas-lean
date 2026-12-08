# Polynomial sequence length: two-state clock case

This page asks how long the root sequence must be, as a function of the number of leaves $n$, to recover the tree topology without an alignment. Sequences evolve by two-state substitutions, insertions and deletions under a molecular clock.

**Setting.** Sequences evolve on an $n$-leaf rooted binary tree under the two-state substitution–insertion–deletion process of [the state-deviation correlation model](expected-state-deviation-correlation-under-an-indel-process.md). Each edge $e$ has an evolutionary time, or branch length, $t_e$. Along each edge every site flips at rate $\nu_e$ and is deleted at rate $\mu_e$, and new uniform sites are inserted at rate $\lambda_e$. $k_r$ denotes the root sequence length. The leaves are contemporaneous when the sum of the times $t_e$ on the path from the root to a leaf is the same for every leaf. The molecular clock means that the leaves are contemporaneous and that the rates are common to all edges. The constants $f,g,\underline{\nu},\overline{\nu},\overline{\lambda},\overline{\mu}$ do not depend on $n$, and $\beta',\beta''$ are positive exponents. The reconstruction problem asks for the tree topology from the leaf sequences alone, without a given alignment.

**Theorem.** Assume the molecular clock (all leaves contemporaneous and $\nu_e=\nu$, $\lambda_e=\lambda$, $\mu_e=\mu$ for all $e$), branch lengths $f<t_e<g$ for constants $0<f<g<\infty$ independent of $n$, and $0<\underline{\nu}<\nu<\overline{\nu}$, $0\le\lambda<\overline{\lambda}$, $0\le\mu<\overline{\mu}$ for constants independent of $n$. Then for every $\beta'>0$ there is $\beta''>0$ and a polynomial-time algorithm that returns the correct tree with failure probability at most $n^{-\beta'}$ whenever $k_r \ge n^{\beta''}$.

In particular, constant (not vanishing) indel rates are allowed, at the cost of a polynomial rather than polylogarithmic sequence length.

## Expansion

The proof has four steps. First, the expected block statistic is computed exactly through the branching-process moments of the [state-deviation correlation](expected-state-deviation-correlation-under-an-indel-process.md), which defines an additive metric. Second, moment-generating-function bounds on the length process show that, under the stated assumptions, every site is displaced by at most $O(\sqrt{k\log k})$ positions. Third, each sequence is cut into consecutive blocks of length about $k^{\zeta}$ with $\zeta>1/2$. Because displacements are much smaller than blocks, matching blocks across leaves share most of their homologous sites, and the block correlations have approximately the right expectation. Fourth, conditional on the high-probability length and displacement events, the block estimates are independent enough to concentrate. With all pairwise distances estimated to small additive error, a standard distance-based reconstruction applies. The polynomial requirement comes from needing many blocks, each long enough to dominate the displacement.

## Depends on

- [Expected state-deviation correlation under an indel process](expected-state-deviation-correlation-under-an-indel-process.md)

## Proof depends on

- [Expected state-deviation correlation under an indel process](expected-state-deviation-correlation-under-an-indel-process.md)

## Sources

- Constantinos Daskalakis and Sebastien Roch, "Alignment-free phylogenetic reconstruction: sample complexity via a branching process analysis", arXiv:1109.5002 (2011), Section 1.2, Theorem 2, <https://doi.org/10.48550/arXiv.1109.5002>. Published version: The Annals of Applied Probability 23(2) (2013), 693–721, <https://doi.org/10.1214/12-aap852>; the locator above refers to the arXiv version.
