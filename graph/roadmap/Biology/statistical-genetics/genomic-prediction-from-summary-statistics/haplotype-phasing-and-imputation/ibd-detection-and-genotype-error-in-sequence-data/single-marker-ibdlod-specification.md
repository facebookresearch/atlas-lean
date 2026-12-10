# Single Marker IBDLod specification

The single-marker IBD1 LOD score under independent biallelic allele errors, together with
its probability identities. Each allele law is a probability mass function, so frequencies
sum to one and the error probability lies in [0, 1]. The IBD model samples one shared and two
unshared ancestral alleles; the non-IBD model samples four independent observed alleles.
Both models use the supplied Hardy–Weinberg offspring law. AB combines both allele orientations.

The three approximate displayed IBD probabilities are stated as exact identities with the
omitted three- and four-error contributions in the final parentheses. Dropping those
contributions gives the source's approximations; no small-error hypothesis is imposed. The
AA/BB identity is exact. Allele exchange supplies the remaining cases. The frequency inverse
is asserted only when its denominator is nonzero. Complete calls with positive likelihoods
have the base-10 log likelihood ratio; a zero IBD likelihood and positive null likelihood
has score minus infinity. Scores on zero null likelihood events are unspecified. Any missing
allele gives zero. With positive null likelihoods for complete calls, adding marker scores takes
the extended log of the product of their likelihood ratios, with marker-specific allele and
error laws.
Missing markers contribute a neutral likelihood ratio of one.

Not proved here (context from the source): thresholding maximal intervals, linear segment
scanning, and thinning markers to approximate linkage equilibrium are applications of these
scores, and the product has a joint-likelihood interpretation when marker data are independent
under both models.

## Sources

- B. L. Browning and S. R. Browning, "Detecting identity by descent and estimating genotype error rates in sequence data", The American Journal of Human Genetics 93 (2013), 840–851, Material and Methods ("IBD LOD Score", "Analysis Allele Error Rate"), Table 1 and Appendix A, https://doi.org/10.1016/j.ajhg.2013.09.014.
