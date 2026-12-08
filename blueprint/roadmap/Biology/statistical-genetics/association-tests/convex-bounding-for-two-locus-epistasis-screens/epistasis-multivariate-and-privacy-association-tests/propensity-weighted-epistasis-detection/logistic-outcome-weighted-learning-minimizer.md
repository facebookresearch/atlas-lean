# Logistic outcome-weighted learning minimizer

This page studies a case-only method for epistasis detection. It predicts a binarized target SNP from the rest of the genotype, and it weights each prediction error by the phenotype and the inverse conditional probability of the target. The question is which function minimizes the expected weighted logistic loss, and how that function relates to the epistatic effect.

Let $X \in \{0,1,2\}^p$ be a genotype, $A \in \{-1, +1\}$ a binarized target SNP, and $Y \ge 0$ a phenotype ($Y \in \{0, 1\}$ for case–control). Let $\mathbb P(A \mid X)$ be the conditional probability, given $X$, of the observed value of $A$. Let

$$\delta(X) = \tfrac12\big[\mathbb E(Y \mid A = +1, X) - \mathbb E(Y \mid A = -1, X)\big]$$

be half the difference of the expected phenotype at the two target values. The SNPs in its support are those in epistasis with $A$. In $\phi$ below, $e^{-u}$ is the exponential function.

**Lemma.** Assume that every genotype $x \in \{0,1,2\}^p$ has $\mathbb P(X = x) > 0$, that $\mathbb P(A = +1 \mid X = x)$ and $\mathbb P(A = -1 \mid X = x)$ are both strictly positive, and that $\mathbb E[Y \mid A = +1, X = x]$ and $\mathbb E[Y \mid A = -1, X = x]$ are both finite and strictly positive. For a non-increasing loss with the logistic form $\phi(u) = \log(1 + e^{-u})$, any minimizer $d^* \in \arg\min_{d : \{0,1,2\}^p \to \mathbb R}\ \mathbb E\Big[\frac{Y}{\mathbb P(A \mid X)}\,\phi\big(A\,d(X)\big)\Big]$ satisfies $d^*(x) = \ln\dfrac{\mathbb E[Y \mid A = +1, X = x]}{\mathbb E[Y \mid A = -1, X = x]}$; hence $d^*$ has the same sign as $\delta$ everywhere, and estimating it is a logistic regression of $A$ on $X$ with sample weights $W = Y/\mathbb P(A \mid X)$.

## Depends on

- [Propensity score](../../../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/propensity.md)

## Proof depends on

None.

## Expansion

Conditionally on $X = x$, the objective is $\phi(u)\,\mathbb E[Y \mid A = 1, x] + \phi(-u)\,\mathbb E[Y \mid A = -1, x]$. With the logistic loss, its stationarity condition gives $e^{u}$ equal to the ratio. With $Y \in \{0,1\}$, controls get weight zero. This gives a case-only analysis, and the weights handle the dependence between $A$ and $X$, so no independence assumption is needed. Propensity scores come from a haplotype hidden Markov model on the target's chromosome after removing SNPs in tight LD with the target, and the support is chosen by elastic net with stability selection.

## Sources

- L. Slim, C. Chatelain, C.-A. Azencott, J.-P. Vert, "Novel methods for epistasis detection in genome-wide association studies", PLoS ONE 15(11) (2020) e0242927, Lemma 1 with Eqs. (5)–(6) (section "Outcome weighted learning"), <https://doi.org/10.1371/journal.pone.0242927>, PMCID PMC7703915.
