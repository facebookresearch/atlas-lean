# Minimum normalized coverage depth for perfect reconstruction

In the [circular shotgun sampling model](iid-circular-shotgun-sampling-model.md), an assembly algorithm maps the reads $\mathcal R$ to an estimated whole sequence $\hat s=\hat s(\mathcal R)$. Perfect reconstruction means $\hat s=s$. Its error event is

$$
\mathcal E=\{\hat s\ne s\},
$$

with probability taken over the random DNA sequence and the sampling locations.

For $0<\varepsilon<1$, let $N_{\min}(\varepsilon,G,L)$ be the minimum number of reads for which an assembly algorithm reconstructs with probability at least $1-\varepsilon$, taking the value $\infty$ when no finite number of reads attains that probability. Let $N_{\mathrm{cov}}(\varepsilon,G,L)$ be the minimum number of reads that achieve complete coverage—meaning every nucleotide is [covered by at least one read](../../coverage-error-and-sampling-models-of-sequencing/lander-waterman-coverage-model/covers.md)—with probability at least $1-\varepsilon$.

Throughout, $\log$ denotes the natural logarithm. For fixed $\bar L=L/\log G>0$, the minimum normalized coverage depth is the limiting ratio

$$
c_{\min}(\bar L)
=
\lim_{G\to\infty,\ L=\bar L\log G}
\frac{N_{\min}(\varepsilon,G,L)}
     {N_{\mathrm{cov}}(\varepsilon,G,L)}.
$$

## Depends on

- [I.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md)
- [Read covering a base of a circular genome](../../coverage-error-and-sampling-models-of-sequencing/lander-waterman-coverage-model/covers.md)

## Proof depends on

None.

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, Section 2, “I.i.d. DNA Model,” Section 2.1, “Formulation and Result,” definition of minimum normalized coverage depth (natural logarithm as in Section 2.2's $(\sum_i p_i^2)^\ell = e^{-\ell H_2(p)}$). <https://arxiv.org/abs/1203.6233>
