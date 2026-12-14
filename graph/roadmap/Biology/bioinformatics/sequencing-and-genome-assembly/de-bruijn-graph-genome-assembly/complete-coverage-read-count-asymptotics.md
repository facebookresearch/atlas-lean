# Complete-coverage read-count asymptotics

In the [circular shotgun sampling model](iid-circular-shotgun-sampling-model.md), let $N_{\mathrm{cov}}(\varepsilon,G,L)$ be the [minimum number of reads for complete coverage](minimum-normalized-coverage-depth.md), with $\log$ denoting the natural logarithm. For every $\varepsilon\in(0,1)$ and every fixed $\bar L>0$,

$$
\lim_{L,G\to\infty,\ L/\log G=\bar L}
\frac{N_{\mathrm{cov}}(\varepsilon,G,L)}
     {G/\bar L}
=1.
$$

## Depends on

- [I.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md)
- [Minimum normalized coverage depth for perfect reconstruction](minimum-normalized-coverage-depth.md)

## Proof depends on

- Lander and Waterman (1988), coupon-collector-style coverage argument cited in arXiv:1203.6233 Section 2.3 (the source gives an intuitive spacing justification rather than a proof).

## Expansion

- Proof of the coupon-collector coverage asymptotics from Lander and Waterman, *Genomic mapping by fingerprinting random clones: a mathematical analysis*, Genomics 2 (1988), 231–239 (cited in arXiv:1203.6233 Section 2.3, Lemma 3).

## Related pages

- [Lander–Waterman limit for the uncovered fraction](../../coverage-error-and-sampling-models-of-sequencing/lander-waterman-coverage-model/tendsto-normalized-count-uncovered.md), which concerns the probability that one selected base remains uncovered.

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, Section 2, “I.i.d. DNA Model,” Section 2.3, “Coverage-limited regime,” Lemma 3. <https://arxiv.org/abs/1203.6233>
