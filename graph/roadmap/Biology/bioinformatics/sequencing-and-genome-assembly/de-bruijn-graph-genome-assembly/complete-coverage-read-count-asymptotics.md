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

None.

## Expansion

- Prove that in the circular shotgun sampling model, $N_{\mathrm{cov}}(\varepsilon,G,L)/(G/\bar L)\to 1$ as $L,G\to\infty$ with $L/\log G=\bar L>0$ for every $\varepsilon\in(0,1)$ (stated without proof in Motahari, Bresler and Tse 2013, arXiv:1203.6233, Section 2.3, Lemma 3, citing Lander and Waterman 1988, *Genomics* 2, 231–239).

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, Section 2.3, Lemma 3. <https://arxiv.org/abs/1203.6233>
