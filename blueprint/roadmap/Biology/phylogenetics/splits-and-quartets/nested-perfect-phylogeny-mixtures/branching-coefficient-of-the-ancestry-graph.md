# Branching coefficient of the ancestry graph

This page defines the branching coefficient of the ancestry graph of a frequency matrix in the perfect phylogeny mixture problem. The coefficient measures how many pairs of mutations the bulk samples order in opposite ways.

Let $F = (f_{p,c}) \in [0,1]^{m \times n}$ give the frequency of mutation $c \in [n]$ in bulk sample $p \in [m]$. Here $m$ is the number of samples and $n$ is the number of mutations. The **ancestry graph** $G_F$ on $[n]$ has an edge $(c,d)$ iff $f_{p,c} \ge f_{p,d}$ for all samples $p$. $E(G_F)$ denotes its edge set.

**Definition.** Among all $\binom{n}{2}$ unordered pairs $\{c,d\}$ of distinct mutations, consider those for which neither $(c,d)$ nor $(d,c)$ is in $E(G_F)$. The **branching coefficient** $\gamma(G_F)$ is the fraction of unordered pairs of this kind; $\gamma(G_F) = 0$ for a single sample ($m = 1$).

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019), Definition 6, <https://doi.org/10.1186/s13015-019-0155-6>, PMCID: PMC6719395.
