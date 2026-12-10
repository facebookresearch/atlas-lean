# Saddle summary of the observed-over-expected map

This page fixes how contact preferences between classes of genomic bins, such as compartment classes, are summarized by averaging a normalized Hi-C map over pairs of classes.

Let $A = (A_{ij})$ be a symmetric (balanced or raw) contact matrix over genomic bins of a region, with the bins numbered in order, and let $V$ be the set of valid (unfiltered) bins. For a separation $s \ge 0$ in bins, $P(s)$ is the mean of $A_{ij}$ over the pairs $i, j \in V$ with $j - i = s$, and the observed-over-expected map is $\tilde A_{ij} = A_{ij} / P(|i - j|)$. The cis compartment profile is an eigenvector of the observed-over-expected matrix of a chromosome, oriented by a phasing track such as GC content. For a class $p$, $i \in p$ means that bin $i$ is assigned to class $p$, and $\operatorname{mean}$ is the arithmetic mean of the listed values.

**Definition.** Given an assignment of bins to classes $1, \dots, Q$ (for example by quantiles of the compartment profile), the saddle summary is the $Q \times Q$ matrix
$$S_{pq} = \operatorname{mean}\{\tilde A_{ij} : i \in p,\ j \in q\}.$$

## Expansion

In a saddle summary, enrichment in the same-class corners relative to the opposite-class corners quantifies compartment strength.

## Sources

- Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna, A. Goloborodko,
  M. Imakaev, B. A. Oksuz, S. V. Venev, Y. Xiao, et al., "Cooltools: enabling high-resolution Hi-C
  analysis in Python", PLoS Computational Biology 20 (2024) e1012067, Results,
  "Pairwise class-averaging & saddles" and Fig 4, <https://doi.org/10.1371/journal.pcbi.1012067> (PMC11098495).
