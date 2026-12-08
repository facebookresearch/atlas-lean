# Optimal unbiased projection estimator of F

Several subspaces give unbiased projection estimators of the individual-specific allele frequencies in the admixture model. This page asks which of these unbiased projection estimators has the smallest expected squared error.

**Setting.** Let $X \in \{0,1,2\}^{m \times n}$ be the genotype matrix of $m$ SNPs in $n$ individuals and $F = \tfrac12 \mathbb{E}[X] \in [0,1]^{m\times n}$ the matrix of individual-specific allele frequencies. Assume that $\operatorname{rank} F = d$ and that

$$F = PQ,\qquad P \in [0,1]^{m \times d},\qquad Q \in \mathbb{R}_{\ge 0}^{d\times n},\ \ \textstyle\sum_{i} q_{ij} = 1\ \ \forall j,$$

where row $i$ of $P$ holds the frequencies of SNP $i$ in the $d$ ancestral populations and column $j$ of $Q$ the admixture proportions of individual $j$. Write $\langle Q\rangle$ for the row space of $Q$. For a subspace $\langle S\rangle$ of $\mathbb{R}^n$ with orthonormal basis $s_1,\dots,s_k$ (row vectors), let $\operatorname{Proj}_{\langle S\rangle}(X) = X\sum_i s_i^{\mathsf T} s_i$, and call $\hat F_{\langle S\rangle} = \tfrac12 \operatorname{Proj}_{\langle S\rangle}(X)$ an estimator of projection form. An estimator $\tilde F$ of $F$ is unbiased if $\mathbb{E}[\tilde F] = F$. For a matrix $A$, $\|A\|_F^2 = \sum_{i,j} a_{ij}^2$ is its squared Frobenius norm.

**Lemma.** Let $X$ be any random matrix with $\tfrac12\mathbb{E}[X] = F$ (the lemma uses only this, not the binomial model). Among all unbiased estimators of this projection form, $\hat F = \tfrac12 \operatorname{Proj}_{\langle Q\rangle}(X)$ minimizes the risk $R(\tilde F, F) = \mathbb{E}\,\|\tilde F - F\|_F^2$.

## Depends on

- [Parameters of the admixture model](../params.md)

## Proof depends on

- [Unbiased projection estimators of F](unbiased-projection-estimators-of-f.md)

## Expansion

Projection onto a subspace missing part of $\langle Q\rangle$ discards signal and is biased; projection onto a larger subspace is unbiased but its extra dimensions fit only noise, which adds variance, so the minimal unbiased choice $\langle Q\rangle$ is risk-optimal.

## Sources

- I. Cabreros, J. D. Storey, "A likelihood-free estimator of population structure bridging admixture models and principal components analysis", Genetics 212(4) (2019) 1009–1029, Lemma 2 (proof in Appendix A.2), <https://doi.org/10.1534/genetics.119.302159>, PMCID PMC6707457.
