# Fixation probability for dominance h > 0

This page asks how likely a beneficial allele that is partly or fully dominant is to fix, in the diffusion limit of a diploid Wright–Fisher population under strong selection, when it starts at a small frequency.

In a diploid Wright–Fisher population of size $N$, a beneficial allele $B$ has genotype fitnesses $BB : Bb : bb = 1+s : 1+sh : 1$ with dominance $h \in [0,1]$. As $N \to \infty$, $s \to 0$ with $2Ns \to \alpha$, its frequency converges to the diffusion

$$dX = \alpha\big(h + X(1-2h)\big)X(1-X)\,dt + \sqrt{X(1-X)}\,dW,$$

where $W$ is a standard Brownian motion. Let $T_0$ and $T_1$ be the first times at which $X$ hits $0$ and $1$. The fixation probability from frequency $x$ is $\mathbb P_x[T_1 < T_0]$, where $\mathbb P_x$ is the law of $X$ started at $x$. A single copy is the start $x = 1/(2N)$, with $\alpha = 2Ns$. Write $\approx$ for asymptotic equivalence as $\alpha \to \infty$ (the ratio of the two sides tends to $1$).

**Proposition.** For $0 < h \le 1$ the fixation probability from $\varepsilon_\alpha$ with $\varepsilon_\alpha\alpha \to 0$ is $\approx 2h\alpha\varepsilon_\alpha$ (about $2hs$ for a single copy).

## Depends on

None.

## Proof depends on

None.

## Sources

- Greg Ewing, Joachim Hermisson, Peter Pfaffelhuber, Johannes Rudolf, "Selective sweeps for recessive alleles and for other modes of dominance", *Journal of Mathematical Biology* 63 (2011), 399–431, <https://doi.org/10.1007/s00285-010-0382-4>; preprint arXiv:1005.5536, <https://doi.org/10.48550/arXiv.1005.5536>. Numbering of the arXiv version: Proposition 4.1 and Remark 4.2 (Section 4).
