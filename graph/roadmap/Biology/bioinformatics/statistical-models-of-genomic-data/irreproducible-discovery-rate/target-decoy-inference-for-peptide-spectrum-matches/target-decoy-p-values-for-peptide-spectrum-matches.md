# Target–decoy p-values for peptide–spectrum matches

**Setting.** In the source's peptide-matching model, the best scores against a target database and a decoy database give a target and a decoy score for each spectrum. The null indicator $H_h=0$ means that the generating peptide for spectrum $h$ is absent from the target database. The theorem concerns the score distributions, not how to construct a database or compute the scores.

**Proposition.** Let $q$ be a positive integer and fix $g\in\{1,\ldots,q\}$. On a probability space, let $z^T_h,z^D_h$ be measurable real scores and $H_h$ measurable $\{0,1\}$-valued indicators. Assume:

1. The triples $(z^T_h,z^D_h,H_h)$ are independent across $h$ and have the same distribution. The components of a triple need not be independent.
2. The law of $z^T_g$ conditioned on $H_g=0$ equals the unconditional law of $z^D_g$, and the latter has a continuous distribution function. The equality of laws in Lean entails that $H_g=0$ has positive probability.

For the [p-value](../../../../../Probability/nonparametric-survival/distribution-freeness-of-ranks/empirical-pvalue.md) counting **all** decoy scores at most the target score, including the decoy at index $g$ and counting ties,

$$p_g=\frac{1+\#\{h\in\{1,\ldots,q\}:z^D_h\le z^T_g\}}{q+1},$$

one has, for every $u\in[0,1]$,

$$\big|\Pr(p_g\le u\mid H_g=0)-u\big|\le\frac2q.$$

The bound is uniform over $u$. The companion [upper-tail result](../abs-cond-measure-real-empirical-pvalue-l.md) instead counts decoys at least as large as the target.

## Remarks

**The source's version.** McKennan, Sang and Shi conclude: "If Assumptions (i) and (ii) hold, this suggests we can determine a p-value for the null hypothesis $H_g = 0$ and use the method proposed in Storey [21] to estimate DI-fdr$_g$" (Section 3.1, after Proposition 3.1), where $\text{DI-fdr}_g = \Pr(H_g = 0 \mid S_g, t_g)$ is the database incompleteness error rate (3.2); the authors "only use the decoy database to control database incompleteness errors via DI-fdr$_g$" (Section 3.2). Of the assumptions the source writes: "Assumption (i) is technical and (ii) requires decoy scores mirror target scores for spectra with generators not in $\mathcal{T}$, which we show appears to hold in Section S3.3 of the Supplement" (Section 3.1).

## Sources

- C. McKennan, Z. Sang and Y. Shi, "A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification", *The Annals of Applied Statistics* 19(1) (2025), 614–636, <https://doi.org/10.1214/24-aoas1975>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2110.07818v1.
- C. McKennan, Z. Sang and Y. Shi, "A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification", preprint arXiv:2110.07818v1 (2021), Section 3 (the setting and $H_g$), Section 3.1 ((3.1b), (3.2), Proposition 3.1 and the paragraph after it), Section 3.2 and the proof in Supplement §S8.1, <https://arxiv.org/abs/2110.07818v1>.
