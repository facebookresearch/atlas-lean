# Sweep length for dominance 0 < h < 1

This page gives the mean and the variance of the length of a sweep of a beneficial allele with incomplete dominance, from its appearance to its fixation, in the diffusion limit of a diploid Wright–Fisher population as selection becomes strong.

In a diploid Wright–Fisher population of size $N$, a beneficial allele $B$ has genotype fitnesses $BB : Bb : bb = 1+s : 1+sh : 1$ with dominance $h \in [0,1]$. As $N \to \infty$, $s \to 0$ with $2Ns \to \alpha$, its frequency converges to the diffusion

$$dX = \alpha\big(h + X(1-2h)\big)X(1-X)\,dt + \sqrt{X(1-X)}\,dW,$$

where $W$ is a standard Brownian motion. Let $T_0$ and $T_1$ be the first times at which $X$ hits $0$ and $1$, and write $\mathbb P_x$ for the law of $X$ started at $x$. Let $X^*$ be this diffusion started at $0$ and conditioned to hit $1$, and $T^*$ its fixation time (the length of the sweep, in diffusion time units). Write $\mathbb E_0$ and $\mathrm{Var}_0$ for expectation and variance with $X^*$ started at $0$, $\approx$ for asymptotic equivalence as $\alpha \to \infty$ (the ratio of the two sides tends to $1$), and $o(\alpha^{-1})$ for a term that tends to $0$ after multiplication by $\alpha$. Euler's constant is $\gamma = \lim_{m\to\infty}\big(\sum_{k=1}^m 1/k - \log m\big) \approx 0.5772$.

**Theorem (incomplete dominance).** For $0 < h < 1$,

$$\mathbb E_0[T^*] = \frac{\log(2\alpha) + \gamma + (2-3h)\log h + (3h-1)\log(1-h)}{\alpha h(1-h)} + o(\alpha^{-1}), \qquad \mathrm{Var}_0[T^*] \approx \frac{1}{\alpha^2}\Big(\frac{c'}{h^2} + \frac{c''}{(1-h)^2}\Big),$$

with $\gamma$ Euler's constant and some constants $0 < c', c'' < \infty$ that do not depend on $h$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The conditioned diffusion $X^*$ has drift $\alpha(h + X(1-2h))X(1-X) + X(1-X)\,\partial_x\log\mathbb P_x[T_1 < T_0]$. For $h > 0$ the drift near $0$ is linear, $\approx \alpha h X$, so the sweep splits into a logistic-like middle phase and two boundary phases of length $\log\alpha/(\alpha h)$ and $\log\alpha/(\alpha(1-h))$, which produce the $1/(h(1-h))$ prefactor.

## Sources

- Greg Ewing, Joachim Hermisson, Peter Pfaffelhuber, Johannes Rudolf, "Selective sweeps for recessive alleles and for other modes of dominance", *Journal of Mathematical Biology* 63 (2011), 399–431, <https://doi.org/10.1007/s00285-010-0382-4>; preprint arXiv:1005.5536, <https://doi.org/10.48550/arXiv.1005.5536>. Numbering of the arXiv version: Theorem 3, part 1 (Section 4).
