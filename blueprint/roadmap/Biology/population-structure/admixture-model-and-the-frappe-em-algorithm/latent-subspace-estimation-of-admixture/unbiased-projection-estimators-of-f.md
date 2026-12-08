# Unbiased projection estimators of F

In the admixture model, one can estimate the individual-specific allele frequencies by projecting the rows of the genotype matrix onto a subspace. This page asks which subspaces make that projection estimator unbiased.

**Setting.** Let $X \in \{0,1,2\}^{m \times n}$ be the genotype matrix of $m$ SNPs in $n$ individuals and $F = \tfrac12 \mathbb{E}[X] \in [0,1]^{m\times n}$ the matrix of individual-specific allele frequencies. Assume that $\operatorname{rank} F = d$ and that

$$F = PQ,\qquad P \in [0,1]^{m \times d},\qquad Q \in \mathbb{R}_{\ge 0}^{d\times n},\ \ \textstyle\sum_{i} q_{ij} = 1\ \ \forall j,$$

where row $i$ of $P$ holds the frequencies of SNP $i$ in the $d$ ancestral populations and column $j$ of $Q$ the admixture proportions of individual $j$. Write $\langle Q\rangle$ for the row space of $Q$. Because $F = PQ$, every row of $F$ lies in $\langle Q\rangle$. For a subspace $\langle S\rangle$ of $\mathbb{R}^n$ with orthonormal basis $s_1,\dots,s_k$ (row vectors), let $\operatorname{Proj}_{\langle S\rangle}(X) = X\sum_i s_i^{\mathsf T} s_i$. This matrix is $X$ with each row projected onto $\langle S\rangle$. An estimator $\tilde F$ of $F$ is unbiased if $\mathbb{E}[\tilde F] = F$.

**Lemma.** For any random matrix $X$ with $\tfrac12\mathbb{E}[X] = F$ (the lemma uses only this, not the binomial model), the estimator $\hat F_{\langle S\rangle} = \tfrac12 \operatorname{Proj}_{\langle S\rangle}(X)$ is unbiased for $F$ if and only if $\langle Q\rangle \subseteq \langle S\rangle$.

## Depends on

- [Parameters of the admixture model](../params.md)

## Proof depends on

None.

## Expansion

Projection onto a subspace missing part of $\langle Q\rangle$ discards signal and is biased; projection onto a larger subspace is unbiased.

## Sources

- I. Cabreros, J. D. Storey, "A likelihood-free estimator of population structure bridging admixture models and principal components analysis", Genetics 212(4) (2019) 1009–1029, Lemma 1 (proof in Appendix A.1), <https://doi.org/10.1534/genetics.119.302159>, PMCID PMC6707457.
