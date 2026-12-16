# Observed agreement probability of two independent base calls

Let two reads cover the same nucleotide position of a fragment, whose true base is $t \in \{\mathrm{A},\mathrm{C},\mathrm{G},\mathrm{T}\}$. Suppose the calls $X$ and $Y$ are independent given $t$, that $X$ is wrong with probability $e_x$ and $Y$ with probability $e_y$, where $e_x, e_y \in [0, 1]$ are any error probabilities (in practice those of their [Phred quality scores](phred-quality-score-and-base-call-error-probability.md)), and that a wrong call is uniformly distributed over the three bases other than $t$. Then

$$\Pr(X = Y) = (1 - e_x)(1 - e_y) + \frac{e_x e_y}{3}, \qquad \Pr(X \ne Y) = e_x + e_y - \frac{4}{3} e_x e_y .$$

Moreover, conditional on observing $X = Y$, the probability that the shared call is the true base is

$$\Pr(X = t \mid X = Y) = \frac{(1 - e_x)(1 - e_y)}{(1 - e_x)(1 - e_y) + e_x e_y / 3}.$$

The denominator $\Pr(X = Y)$ vanishes exactly when one of $e_x, e_y$ is $0$ and the other $1$; then, by convention, conditioning on the null event $\{X = Y\}$ gives the zero measure and $x / 0 = 0$, so both sides are $0$.

## Proof sketch

Agreement happens either when both calls are correct, with probability $(1-e_x)(1-e_y)$, or when both are wrong and pick the same one of the three wrong bases, with probability $e_x e_y \cdot 3 \cdot (1/3)^2 = e_x e_y/3$; one correct and one wrong call can never agree. The complement gives the mismatch probability, and Bayes' rule gives the conditional statement.

## Remarks

The source's claims beyond the statement above. PEAR uses quality scores to weight candidate overlaps: it weights an observed match by the estimated chance that the true bases agree, and an observed mismatch by the estimated chance that they differ (Section 2.1). These are conditioned on the observed calls, rather than on a fixed shared true base.

## Sources

- J. Zhang, K. Kobert, T. Flouri, A. Stamatakis, "PEAR: a fast and accurate Illumina Paired-End reAd mergeR", Bioinformatics 30(5) (2014) 614-620, Section 2.1 (error probabilities from quality scores, errors as independent events, and the match probabilities that weight the assembly score). <https://doi.org/10.1093/bioinformatics/btt593> (PMC3933873)
- A. P. Masella, A. K. Bartram, J. M. Truszkowski, D. G. Brown, J. D. Neufeld, "PANDAseq: paired-end assembler for illumina sequences", BMC Bioinformatics 13 (2012) 31, section "Implementation" (uniform bases and equiprobable sequencing errors; under that model, agreement of the true bases conditional on agreeing calls gives the same polynomial as the first identity with the roles reversed). <https://doi.org/10.1186/1471-2105-13-31> (PMC3471323)
