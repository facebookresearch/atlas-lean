# Tavaré, Balding, Griffiths and Donnelly's conditional distribution of coalescence times given the number of segregating sites

Under Kingman's coalescent with infinite-sites mutation, the conditional law of the genealogy given $S = k$ segregating sites is the prior tilted by the Poisson likelihood, giving explicit transforms and an exact rejection sampler.

Let $n \ge 2$ and $\theta \gt 0$, let $T_j \sim \mathrm{Exp}(\binom j2)$, $2 \le j \le n$, be the independent epoch lengths of Kingman's $n$-coalescent, $T_{\mathrm{MRCA}} = \sum_jT_j$ and $L = \sum_jjT_j$, and let mutations fall at rate $\theta/2$ per lineage, so that the number $S$ of segregating sites given the genealogy is Poisson with mean $\theta L/2$.

**Theorem (Tavaré, Balding, Griffiths and Donnelly, 1997).** For each $k \ge 0$ the conditional law of the genealogy given $S = k$ has density $e^{-\theta L/2}(\theta L/2)^k/(k!\,P(S = k))$ with respect to its prior. In particular, for $s \ge 0$,

$$
\mathbb E\bigl[e^{-sT_{\mathrm{MRCA}}}\,\mathbf 1\{S = k\}\bigr] = \frac{(-\theta/2)^k}{k!}\,\frac{\partial^k}{\partial\lambda^k}\prod_{j=2}^{n}\frac{\binom j2}{\binom j2 + s + j\lambda}\,\Bigg|_{\lambda = \theta/2},
$$

and $L$ given $S = k$ has density $f_L(l)e^{-\theta l/2}(\theta l/2)^k/(k!\,P(S = k))$, where $f_L(l) = \sum_{i=1}^{n-1}(-1)^{i-1}\binom{n-1}{i}\frac i2e^{-il/2}$ and $P(S = k) = \sum_{i=1}^{n-1}(-1)^{i-1}\binom{n-1}{i}\frac i\theta\bigl(\frac{\theta}{i+\theta}\bigr)^{k+1}$ is Tavaré's formula. For fixed $\theta$, simulating genealogies independently and accepting each with probability $(\theta L/(2k))^ke^{k - \theta L/2}$ (or $e^{-\theta L/2}$ if $k = 0$), the Poisson likelihood divided by its maximum, samples exactly from the conditional law. With a prior on $\theta$, each attempt draws a fresh pair $(\theta, \text{genealogy})$ from the joint prior and accepts with the same probability at that $\theta$; accepted pairs follow the joint posterior given $S = k$.

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)
- [Tavaré's formula for the number of segregating sites](../infinite-sites-sampling-formula/seg-sites-prob.md)

## Proof depends on

- [Sums of independent exponential variables with distinct rates are hypoexponential](../../../../Probability/distributions/continuous/has-law-sum-hypoexp-measure.md)
- [Rejection sampling outputs the target law](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/rejection-sampling/tsum-rejections-mul-trial.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kingman's coalescent, independence of the epochs, and the conditional Poisson law of the number of segregating sites given the total length.
2. The joint Laplace transform of $(T_{\mathrm{MRCA}}, L)$, differentiation in $\lambda$ to obtain the joint law with $\{S = k\}$, and the hypoexponential density of $L$.
3. Exactness of the rejection algorithm, since the acceptance probability is the Poisson likelihood divided by its maximum $k^ke^{-k}/k!$, and extension to a prior on $\theta$.

## Sources

- [Tavaré, Balding, Griffiths and Donnelly, *Inferring Coalescence Times From DNA Sequence Data*, Genetics (1997)](https://doi.org/10.1093/genetics/145.2.505)
