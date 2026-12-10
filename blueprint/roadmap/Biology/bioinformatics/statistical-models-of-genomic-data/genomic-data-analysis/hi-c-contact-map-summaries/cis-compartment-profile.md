# Cis compartment profile

This page fixes how a one-dimensional profile of active and inactive chromatin compartments along a chromosome is extracted from its Hi-C contact matrix, and how the arbitrary sign and order of eigenvectors are resolved.

Let $A = (A_{ij})$ be a symmetric (balanced or raw) contact matrix over the genomic bins of a chromosome, with the bins numbered in order, and let $V$ be the set of valid (unfiltered) bins. For a separation $s \ge 0$ in bins, $P(s)$ is the mean of $A_{ij}$ over the pairs $i, j \in V$ with $j - i = s$, and the observed-over-expected matrix is $\tilde A_{ij} = A_{ij} / P(|i - j|)$. A phasing track is a per-bin genomic signal known to mark activity, such as GC content or gene density.

**Definition.** The cis compartment profile is the leading eigenvector (or another selected eigenvector) of the observed-over-expected matrix $\tilde A$ of a chromosome, with its sign and order fixed by correlation with a phasing track such as GC content.

## Expansion

Dividing by $P(s)$ removes the polymer trend so that locus-specific features, notably the plaid pattern of active and inactive compartments, dominate the matrix; the leading eigenvector of that matrix then separates the two compartment types, but an eigenvector is defined only up to sign, hence the phasing track.

## Sources

- Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna, A. Goloborodko,
  M. Imakaev, B. A. Oksuz, S. V. Venev, Y. Xiao, et al., "Cooltools: enabling high-resolution Hi-C
  analysis in Python", PLoS Computational Biology 20 (2024) e1012067, Results,
  "Compartmentalization" and Fig 3, <https://doi.org/10.1371/journal.pcbi.1012067> (PMC11098495).
