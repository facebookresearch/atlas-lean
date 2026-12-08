# Latent subspace estimation of the row space of Q

The row space of the admixture proportions matrix is latent, so it is not observed directly. This page asks how to estimate that row space from the genotype matrix alone in the admixture model, when the number of SNPs grows large.

**Model.** Let $X \in \{0,1,2\}^{m \times n}$ be the genotype matrix of $m$ SNPs in $n$ individuals, with entries $x_{ij}$, and $F = \tfrac12 \mathbb{E}[X] \in [0,1]^{m\times n}$ the matrix of individual-specific allele frequencies, with entries $f_{ij}$. The admixture model assumes that the genotypes are generated independently, $x_{ij} \mid f_{ij} \sim \mathrm{Binomial}(2, f_{ij})$, that $\operatorname{rank} F = d \ll n \ll m$, and that

$$F = PQ,\qquad P \in [0,1]^{m \times d},\qquad Q \in \mathbb{R}_{\ge 0}^{d\times n},\ \ \textstyle\sum_{i} q_{ij} = 1\ \ \forall j,$$

where row $i$ of $P$ holds the frequencies of SNP $i$ in the $d$ ancestral populations and column $j$ of $Q$ the admixture proportions of individual $j$. Write $\langle Q\rangle$ for the row space of $Q$.

**Notation.** For each individual $j \in \{1,\dots,n\}$, let $\hat\delta_j = \tfrac1m \sum_{i=1}^m (2x_{ij} - x_{ij}^2)$. So $\hat\delta_1 = \tfrac1m \sum_{i=1}^m (2x_{i1} - x_{i1}^2)$ is the value for the first individual and $\hat\delta_n = \tfrac1m \sum_{i=1}^m (2x_{in} - x_{in}^2)$ the value for the last. Let $D = \operatorname{diag}(\hat\delta_1,\dots,\hat\delta_n)$ be the $n \times n$ diagonal matrix with these entries, and

$$G = \tfrac1m X^{\mathsf T} X - D.$$

The top $d$ eigenvectors of $G$ are the eigenvectors of its $d$ largest eigenvalues. Write $\langle v_1,\dots,v_d\rangle$ for the span of vectors $v_1,\dots,v_d$, and $A \,\triangle\, B$ for the symmetric set difference of sets $A$ and $B$.

**Theorem.** Assume the independent binomial model above, with $n$ and $d$ fixed as $m \to \infty$. The top $d$ eigenvectors $v_1,\dots,v_d$ of the matrix $G$ defined above span $\langle Q\rangle$ asymptotically: with probability 1, $\lim_{m\to\infty} \langle v_1,\dots,v_d\rangle \,\triangle\, \langle Q\rangle = \emptyset$, and the smallest $n - d$ eigenvalues of $G$ converge to $0$.

## Depends on

- [Parameters of the admixture model](../params.md)

## Proof depends on

None.

## Expansion

The diagonal correction $D$ uses the binomial model and the independence of the genotypes: it removes the binomial sampling variance from the diagonal of $\tfrac1m X^{\mathsf T}X$, since $\mathbb{E}[x_{ij}^2] = \mathbb{E}[x_{ij}]^2 + \operatorname{Var}(x_{ij})$ and, for $x_{ij} \sim \mathrm{Binomial}(2, f_{ij})$, $\mathbb{E}[2x_{ij} - x_{ij}^2] = 2f_{ij}(1 - f_{ij}) = \operatorname{Var}(x_{ij})$, while independence makes the off-diagonal entries unbiased for those of $\tfrac1m\,\mathbb{E}[X]^{\mathsf T}\mathbb{E}[X]$; what remains is asymptotically a rank-$d$ matrix with row space $\langle Q\rangle$.

## Sources

- I. Cabreros, J. D. Storey, "A likelihood-free estimator of population structure bridging admixture models and principal components analysis", Genetics 212(4) (2019) 1009–1029, Theorem 1, <https://doi.org/10.1534/genetics.119.302159>, PMCID PMC6707457.
