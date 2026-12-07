# Counting PPM solutions is #P-complete

This page is about the computational complexity of counting the solutions of the perfect phylogeny mixture problem, including the case where only two bulk samples are given.

Let $F = (f_{p,c}) \in [0,1]^{m \times n}$ give the frequency of mutation $c \in [n]$ in bulk sample $p \in [m]$. Here $m$ is the number of samples. A solution of the **perfect phylogeny mixture (PPM) problem** is a pair $(U, B)$ with $F = UB$. Here $B$ is a complete perfect phylogeny matrix, with one row per vertex of a rooted tree whose edges are labelled by the non-founder mutations. $U$ is a nonnegative mixture matrix whose rows sum to at most one, because the normal clone is omitted. The counting problem **#PPM** asks, given $F$, for the number of PPM solutions.

**Theorem.** Counting PPM solutions (#PPM) is #P-complete, even for $m = 2$ samples.

## Depends on

- [Perfect phylogeny for a binary character matrix](../splits-compatibility-ultrametrics-and-upgma/is-perfect-phylogeny.md)

## Proof depends on

None.

## Expansion

Hardness is proved by a reduction from Subset Sum, strengthening the NP-completeness of deciding PPM with two samples.

## Sources

- Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019), Theorem 11, <https://doi.org/10.1186/s13015-019-0155-6>, PMCID: PMC6719395.
