# Recessive sweep fixation probability

This page asks how likely a new beneficial allele that is completely recessive is to fix, in the diffusion limit of a diploid Wright–Fisher population under strong selection, when it starts at a small frequency.

In a diploid Wright–Fisher population of size $N$, a beneficial allele $B$ has genotype fitnesses $BB : Bb : bb = 1+s : 1+sh : 1$ with dominance $h \in [0,1]$. Here $h = 0$, so the allele is completely recessive. As $N \to \infty$, $s \to 0$ with $2Ns \to \alpha$, its frequency converges to the diffusion

$$dX = \alpha X^2(1-X)\,dt + \sqrt{X(1-X)}\,dW,$$

where $W$ is a standard Brownian motion. Let $T_0$ and $T_1$ be the first times at which $X$ hits $0$ (loss) and $1$ (fixation). The allele fixes when $T_1 < T_0$. Write $\mathbb P_x$ for the law of $X$ started at frequency $x$, and $\approx$ for asymptotic equivalence as $\alpha \to \infty$ (the ratio of the two sides tends to $1$).

**Proposition.** For $h = 0$, a new allele at frequency $\varepsilon_\alpha$ with $\varepsilon_\alpha\sqrt\alpha \to 0$ fixes with probability $\approx 2\varepsilon_\alpha\sqrt{\alpha/\pi}$, that is, $\mathbb P_{\varepsilon_\alpha}[T_1 < T_0] \approx 2\varepsilon_\alpha\sqrt{\alpha/\pi}$.

## Depends on

- [Fixation probability of a recessive allele](../../population-genetics/diffusion-theory/selection-and-dominance-in-kimura-s-fixation-pro/fixation-prob-dominance-zero-h.md)

## Proof depends on

- [Fixation probability of a recessive allele](../../population-genetics/diffusion-theory/selection-and-dominance-in-kimura-s-fixation-pro/fixation-prob-dominance-zero-h.md)

## Sources

- Greg Ewing, Joachim Hermisson, Peter Pfaffelhuber, Johannes Rudolf, "Selective sweeps for recessive alleles and for other modes of dominance", *Journal of Mathematical Biology* 63 (2011), 399–431, <https://doi.org/10.1007/s00285-010-0382-4>; preprint arXiv:1005.5536, <https://doi.org/10.48550/arXiv.1005.5536>. Numbering of the arXiv version: Proposition 3.1 (Section 3).
