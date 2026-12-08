# Modified outcome identity for epistasis

A binarized target SNP can be correlated with the rest of the genotype through linkage disequilibrium. This page asks how the half-difference $\delta$ between the phenotype means at the two target values can be written as the regression function of one observed quantity. The support of $\delta$ gives the SNPs in epistasis with the target.

Let $X \in \{0,1,2\}^p$ be a genotype, $A \in \{-1, +1\}$ a binarized target SNP, and $Y$ a phenotype ($Y \in \{0, 1\}$ for case–control). Decompose

$$\mu(X) = \tfrac12\big[\mathbb E(Y \mid A = +1, X) + \mathbb E(Y \mid A = -1, X)\big], \qquad \delta(X) = \tfrac12\big[\mathbb E(Y \mid A = +1, X) - \mathbb E(Y \mid A = -1, X)\big],$$

and write $\delta(X) = \delta_0 + \delta_1(X)$ with $\mathbb E\,\delta_1(X) = 0$. Here $\delta_0$ is the main effect of $A$, and the SNPs in the support of $\delta_1$ are those in epistasis with $A$. Let $\tilde A = (A+1)/2$ and let $e(X) = \mathbb P(\tilde A = 1 \mid X)$ be the **propensity score**, which is not constant because of linkage disequilibrium.

**Theorem.** With $\tilde Y = Y\Big(\frac{\tilde A}{e(X)} - \frac{1 - \tilde A}{1 - e(X)}\Big)$, one has $\delta(X) = \tfrac12\,\mathbb E[\tilde Y \mid X]$, so the support of $\delta$ can be estimated by sparse regression of $\tilde Y$ on $X$, without modelling $\mu$.

## Depends on

- [Propensity score](../../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/propensity.md)

## Proof depends on

- [Identification of the average treatment effect by inverse probability weighting](../../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/integral-ipw-ate.md)

## Expansion

The identity follows from $\mathbb E[Y\tilde A \mid X] = \mathbb E[Y \mid X, \tilde A = 1]\,e(X)$ and $\mathbb E[Y(1 - \tilde A) \mid X] = \mathbb E[Y \mid X, \tilde A = 0]\,(1 - e(X))$. It generalizes the case $e \equiv 1/2$ of independent $A$ and $X$. Propensity scores come from a haplotype hidden Markov model on the target's chromosome after removing SNPs in tight LD with the target. Shifted, normalized or robust inverse-propensity weights stabilize the estimators, and the support is chosen by elastic net with stability selection.

## Sources

- L. Slim, C. Chatelain, C.-A. Azencott, J.-P. Vert, "Novel methods for epistasis detection in genome-wide association studies", PLoS ONE 15(11) (2020) e0242927, Eqs. (3)–(4) (section "Modified outcome regression"), <https://doi.org/10.1371/journal.pone.0242927>, PMCID PMC7703915.
