# In-degree product bound on PPM solutions

How many solutions can one instance of the perfect phylogeny mixture problem have? This page relates that number to the in-degrees of the ancestry graph, for frequency matrices that have no repeated columns and a founder mutation whose frequency is maximal in every sample.

Let $F = (f_{p,c}) \in [0,1]^{m \times n}$ give the frequency of mutation $c \in [n]$ in bulk sample $p \in [m]$. A solution of the **perfect phylogeny mixture (PPM) problem** is a pair $(U, B)$ with $F = UB$. Here $B$ is a complete perfect phylogeny matrix, with one row per vertex of a rooted tree whose edges are labelled by the non-founder mutations. $U$ is a nonnegative mixture matrix whose rows sum to at most one, because the normal clone is omitted.

The **ancestry graph** $G_F$ on $[n]$ has an edge $(c,d)$ iff $f_{p,c} \ge f_{p,d}$ for all samples $p$. Solutions correspond to spanning arborescences of $G_F$ that satisfy the sum condition. The sum condition says that for every sample $p$ and every vertex $c$, $f_{p,c}$ is at least the sum of $f_{p,d}$ over the children $d$ of $c$. For a mutation $c$, $\deg^{\mathrm{in}}_{G_F}(c)$ is the number of edges $(d,c)$ of $G_F$ that enter $c$.

$G_F$ is acyclic iff $F$ has no repeated columns. A **founder mutation** is a mutation $r$ with $f_{p,r} \ge f_{p,c}$ for all samples $p$ and all mutations $c$; such an $r$ need not exist, so its existence is an assumption below. When $F$ has no repeated columns and a founder mutation $r$ exists, $r$ is the unique source of $G_F$ and every spanning arborescence of $G_F$ is rooted at $r$.

**Theorem.** Let $r$ be a mutation with $f_{p,r} \ge f_{p,c}$ for all samples $p$ and all mutations $c$. If $F$ has no repeated columns, the number of PPM solutions is at most

$$\prod_{c \ne r} \deg^{\mathrm{in}}_{G_F}(c).$$

## Depends on

- [Perfect phylogeny for a binary character matrix](../splits-compatibility-ultrametrics-and-upgma/is-perfect-phylogeny.md)

## Proof depends on

None.

## Expansion

By Tutte's directed matrix-tree theorem, the number of spanning arborescences rooted at $r$ is $\det \hat L_r$. Here $L$ has diagonal entries $\deg^{\mathrm{in}}$ and $-1$ for each edge, and $\hat L_r$ deletes row and column $r$. Ordering vertices topologically makes $\hat L_r$ upper triangular, so the determinant is the product of in-degrees. This bounds the solutions, because only arborescences that satisfy the sum condition count.

## Sources

- Y. Qi, D. Pradhan and M. El-Kebir, "Implications of non-uniqueness in phylogenetic deconvolution of bulk DNA samples of tumors", Algorithms for Molecular Biology 14 (2019), Theorem 10, <https://doi.org/10.1186/s13015-019-0155-6>, PMCID: PMC6719395.
