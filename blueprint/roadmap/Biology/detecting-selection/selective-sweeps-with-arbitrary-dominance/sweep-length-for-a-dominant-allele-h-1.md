# Sweep length for a dominant allele (h = 1)

This page gives the mean length of a sweep of a completely dominant beneficial allele, from its appearance to its fixation, in the diffusion limit of a diploid Wright–Fisher population as selection becomes strong.

In a diploid Wright–Fisher population of size $N$, a beneficial allele $B$ has genotype fitnesses $BB : Bb : bb = 1+s : 1+sh : 1$ with dominance $h \in [0,1]$. As $N \to \infty$, $s \to 0$ with $2Ns \to \alpha$, its frequency converges to the diffusion

$$dX = \alpha\big(h + X(1-2h)\big)X(1-X)\,dt + \sqrt{X(1-X)}\,dW,$$

where $W$ is a standard Brownian motion. For $h = 1$ this is $dX = \alpha X(1-X)^2\,dt + \sqrt{X(1-X)}\,dW$. Let $T_0$ and $T_1$ be the first times at which $X$ hits $0$ and $1$. Let $X^*$ be this diffusion started at $0$ and conditioned to hit $1$ (on the event $T_1 < T_0$), and $T^*$ its fixation time (the length of the sweep, in diffusion time units). Write $\mathbb E_0$ for expectation with $X^*$ started at $0$, and $\approx$ for asymptotic equivalence as $\alpha \to \infty$ (the ratio of the two sides tends to $1$).

**Theorem (complete dominance, $h = 1$).** For $h = 1$, $\mathbb E_0[T^*] - \pi^{3/2}/(2\sqrt\alpha) \approx 3\log\alpha/(2\alpha)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Greg Ewing, Joachim Hermisson, Peter Pfaffelhuber, Johannes Rudolf, "Selective sweeps for recessive alleles and for other modes of dominance", *Journal of Mathematical Biology* 63 (2011), 399–431, <https://doi.org/10.1007/s00285-010-0382-4>; preprint arXiv:1005.5536, <https://doi.org/10.48550/arXiv.1005.5536>. Numbering of the arXiv version: Theorem 3, part 2 (Section 4).
