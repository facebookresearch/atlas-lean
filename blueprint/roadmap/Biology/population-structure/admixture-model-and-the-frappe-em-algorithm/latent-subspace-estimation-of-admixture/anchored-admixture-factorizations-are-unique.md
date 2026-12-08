# Anchored admixture factorizations are unique

The admixture model is not identifiable in general, because many factorizations of the allele frequency matrix satisfy its constraints. This page asks when anchor SNPs or anchor individuals single out one factorization, apart from relabeling the ancestral populations.

**Setting.** Let $F \in [0,1]^{m\times n}$ be the matrix of individual-specific allele frequencies of $m$ SNPs in $n$ individuals, with $\operatorname{rank} F = d$. A factorization of $F$ satisfying the admixture constraints is a pair $(P, Q)$ with

$$F = PQ,\qquad P \in [0,1]^{m \times d},\qquad Q \in \mathbb{R}_{\ge 0}^{d\times n},\ \ \textstyle\sum_{i} q_{ij} = 1\ \ \forall j,$$

where row $i$ of $P$ holds the frequencies of SNP $i$ in the $d$ ancestral populations and column $j$ of $Q$ the admixture proportions of individual $j$. Let $e_i \in \mathbb{R}^d$ be the $i$-th unit row vector. Two factorizations $(P,Q)$ and $(P',Q')$ coincide up to a common permutation of the ancestral populations if $P' = P\Pi^{\mathsf T}$ and $Q' = \Pi Q$ for one $d \times d$ permutation matrix $\Pi$.

**Proposition.** Call a factorization $F = PQ$ satisfying the constraints above *anchored* at a set $S$ of $d$ SNPs if, for each $i \in \{1,\dots,d\}$, some row of $P$ in $S$ equals $\delta_i e_i$ with $\delta_i \ne 0$ and $e_i \in \mathbb{R}^d$ the $i$-th unit row vector ("anchor SNPs"). Then any two factorizations of $F$ anchored at the same set $S$ coincide up to a common permutation of the ancestral populations. The same holds for factorizations anchored at a common set of $d$ unadmixed "anchor individuals" (columns of $Q$ with a single nonzero entry, necessarily $1$).

The uniqueness is among anchored factorizations only: an unanchored factorization of the same $F$ can differ. For example, $P = \begin{pmatrix} 0.5 & 0 \\ 0 & 0.5 \\ 0.3 & 0.6 \end{pmatrix}$ and $Q = \begin{pmatrix} 0.4 & 0.6 \\ 0.6 & 0.4 \end{pmatrix}$ give $F = PQ = P'Q'$ with $P' = PM^{-1} = \begin{pmatrix} 0.45 & 0.05 \\ 0.05 & 0.45 \\ 0.33 & 0.57 \end{pmatrix}$ and $Q' = MQ = \begin{pmatrix} 0.375 & 0.625 \\ 0.625 & 0.375 \end{pmatrix}$, where $M^{-1} = \begin{pmatrix} 0.9 & 0.1 \\ 0.1 & 0.9 \end{pmatrix}$; both satisfy the constraints and are not related by a permutation.

## Depends on

- [Parameters of the admixture model](../params.md)

## Proof depends on

None.

## Sources

- I. Cabreros, J. D. Storey, "A likelihood-free estimator of population structure bridging admixture models and principal components analysis", Genetics 212(4) (2019) 1009–1029, Appendix A.3 (Proposition 1 and its corollary, whose proof compares two factorizations sharing the anchor rows; the source writes $e_i$ with length $n$, which must be $d$), <https://doi.org/10.1534/genetics.119.302159>, PMCID PMC6707457.
