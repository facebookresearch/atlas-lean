# Coloc posterior reweighting under alternative priors

Let $\pi = (p_1, p_2, p_{12})$ and $\pi^* = (p_1^*, p_2^*, p_{12}^*)$ be two choices of [colocalization prior parameters](coloc-prior.md) on a finite set $\iota$ of variants, and let $\mathrm{BF}^{(1)}, \mathrm{BF}^{(2)} : \iota \to \mathbb{R}$ be non-negative per-variant Bayes factors of the two traits, summarising the data $D$. For a prior $\pi$ and one of the five [colocalization hypotheses](coloc-hypothesis.md) $h$, write

$$P(h \mid \pi) = \frac{\sum_{S \,:\, H(S) = h} w_\pi(S)}{\sum_{S} w_\pi(S)}, \qquad P(h \mid D, \pi) = \frac{\sum_{S \,:\, H(S) = h} w_\pi(S)\, \mathrm{BF}(S)}{\sum_{S} w_\pi(S)\, \mathrm{BF}(S)},$$

where $S$ ranges over configurations in $\iota_\ast \times \iota_\ast$, $w_\pi$ is the [unnormalized configuration weight](weight.md) of $\pi$ (weight $1$ on the null configuration), $\mathrm{BF}$ is the [configuration Bayes factor](coloc-bf.md), the same for both priors, and $P(h \mid D, \pi)$ is the ratio of the [colocalization normalization identity](coloc-posterior-eq.md).

**Proposition (prior sensitivity without refitting).** Suppose that, for every hypothesis $h$, $P(h \mid \pi) = 0$ implies $P(h \mid \pi^*) = 0$. Then for every hypothesis $h$

$$P(h \mid D, \pi^*) = \frac{P(h \mid D, \pi)\, P(h \mid \pi^*)/P(h \mid \pi)}{\sum_{h'} P(h' \mid D, \pi)\, P(h' \mid \pi^*)/P(h' \mid \pi)},$$

with the convention $x / 0 = 0$, where $h'$ ranges over the five hypotheses.

## Remarks

The source's claims beyond the statement above.

Wallace (2020), section "Sensitivity analysis": "In the expected case that an investigator does not have a strong prior belief in a single value for … we can use sensitivity analysis to consider whether conclusions are robust over a range of plausible values. Helpfully, it is not necessary to reanalyse the complete dataset multiple times." (symbol elided: $p_{12}$) and "Fig 5 shows an example where conclusions depend heavily on the relative prior belief in $H_3$ and $H_4$ and a conclusion of colocalisation by a decision rule of $P(H_4 \mid D, \pi) > 0.5$ is only valid if prior beliefs are that $H_4$ is at least as likely as $H_3$."

Wallace (2020), section "Conditioning and masking to allow for multiple causal variants": "We also propose an alternative to conditioning which does not depend on allelic alignment and can be used with p-values alone: masking." and "Our proposed masking algorithm relaxes the assumption of a single causal variant by instead assuming that if multiple causal variants exist for any individual trait, they are in linkage equilibrium. It therefore first identifies lead SNPs, then successively masks all SNPs in LD with the top signals(s), testing for significant association in the remainder, and adding SNPs sequentially while residual association remains (Fig 6). When colocalising, each lead SNP is taken in turn, and any SNPs in LD with *any other* lead SNP are masked, by setting the per-SNP Bayes factor to 1 for any SNP-specific hypothesis relating to that SNP/trait pair."

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; sections "Sensitivity analysis" and "Conditioning and masking to allow for multiple causal variants").
