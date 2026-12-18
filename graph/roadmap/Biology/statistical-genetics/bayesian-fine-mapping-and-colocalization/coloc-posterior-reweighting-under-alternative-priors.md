# Coloc posterior reweighting under alternative priors

Let $\pi = (p_1, p_2, p_{12})$ and $\pi^* = (p_1^*, p_2^*, p_{12}^*)$ be two choices of [colocalization prior parameters](coloc-prior.md) on a finite set $\iota$ of variants, and let $\mathrm{BF}^{(1)}, \mathrm{BF}^{(2)} : \iota \to \mathbb{R}$ be non-negative per-variant Bayes factors of the two traits, summarising the data $D$. For a prior $\pi$ and one of the five [colocalization hypotheses](coloc-hypothesis.md) $h$, write

$$P(h \mid \pi) = \frac{\sum_{S \,:\, H(S) = h} w_\pi(S)}{\sum_{S} w_\pi(S)}, \qquad P(h \mid D, \pi) = \frac{\sum_{S \,:\, H(S) = h} w_\pi(S)\, \mathrm{BF}(S)}{\sum_{S} w_\pi(S)\, \mathrm{BF}(S)},$$

where $S$ ranges over configurations in $\iota_\ast \times \iota_\ast$, $w_\pi$ is the [unnormalized configuration weight](weight.md) of $\pi$ (weight $1$ on the null configuration), $\mathrm{BF}$ is the [configuration Bayes factor](coloc-bf.md), the same for both priors, and $P(h \mid D, \pi)$ is the ratio of the [colocalization normalization identity](coloc-posterior-eq.md).

**Proposition (prior sensitivity without refitting).** Suppose that, for every hypothesis $h$, $P(h \mid \pi) = 0$ implies $P(h \mid \pi^*) = 0$. Then for every hypothesis $h$

$$P(h \mid D, \pi^*) = \frac{P(h \mid D, \pi)\, P(h \mid \pi^*)/P(h \mid \pi)}{\sum_{h'} P(h' \mid D, \pi)\, P(h' \mid \pi^*)/P(h' \mid \pi)},$$

with the convention $x / 0 = 0$, where $h'$ ranges over the five hypotheses.

## Remarks

The source's claims beyond the statement above.

Wallace (2020), section "Sensitivity analysis": as an investigator will usually lack a firm prior belief in one value of $p_{12}$, a sensitivity analysis can show whether the conclusions hold up over a span of plausible values, and usefully this needs no repeated reanalysis of the whole dataset; Fig 5 gives an example in which the conclusions hinge on the prior beliefs about $H_3$ relative to $H_4$, and concluding colocalisation by the decision rule $P(H_4 \mid D, \pi) > 0.5$ is valid only under prior beliefs that give $H_4$ a probability no smaller than that of $H_3$.

Wallace (2020), section "Conditioning and masking to allow for multiple causal variants": the paper also proposes masking, another option besides conditioning, which needs no allelic alignment and works from p-values alone. The masking algorithm drops the single-causal-variant assumption and assumes instead that, where a trait has several causal variants, these are in linkage equilibrium: it first finds the lead SNPs, then masks in turn every SNP in LD with the strongest signal(s), checks the remaining SNPs for a significant association, and keeps adding SNPs one by one as long as some association is left (Fig 6). In colocalisation, the lead SNPs are taken one at a time and every SNP in LD with a lead SNP *other* than the one taken is masked, the per-SNP Bayes factor being set to 1 for each SNP-specific hypothesis about the SNP/trait pair concerned.

## Sources

- C. Wallace, "Eliciting priors and relaxing the single causal variant assumption in colocalisation analyses", *PLoS Genetics* 16 (2020), e1008720, <https://doi.org/10.1371/journal.pgen.1008720> (PMC7192519; sections "Sensitivity analysis" and "Conditioning and masking to allow for multiple causal variants").
