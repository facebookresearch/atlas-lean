# Rescaled recessive sweep path limit

This page describes the frequency path of a completely recessive beneficial allele conditioned to fix, after frequency and time are rescaled by the square root of the scaled selection strength, as that strength becomes large.

In a diploid Wright–Fisher population of size $N$, a beneficial allele $B$ has genotype fitnesses $BB : Bb : bb = 1+s : 1+sh : 1$ with dominance $h \in [0,1]$. Here $h = 0$. As $N \to \infty$, $s \to 0$ with $2Ns \to \alpha$, its frequency converges to the diffusion

$$dX = \alpha X^2(1-X)\,dt + \sqrt{X(1-X)}\,dW,$$

where $W$ is a standard Brownian motion. Let $X^*$ be this diffusion started at $0$ and conditioned to hit $1$, so $X^*_t$ is the frequency of $B$ at time $t$ along a sweep. The diffusion $dY = Y^2\,dt + \sqrt Y\,dW$ on $[0,\infty)$, started at $0$ and conditioned to explode, is this process conditioned on the event that it reaches $\infty$ in finite time.

**Lemma (key lemma).** For $h = 0$, as $\alpha \to \infty$, the allele spends most of the sweep at frequencies of order $1/\sqrt\alpha$, where it is mostly in heterozygotes and nearly invisible to selection, and $\sqrt\alpha\,X^*_{t/\sqrt\alpha}$ converges to the diffusion $dY = Y^2\,dt + \sqrt Y\,dW$ conditioned to explode.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $h = 0$ the drift of the conditioned diffusion near $0$ is quadratic, and under the scaling $Y_t = \sqrt\alpha\,X_{t/\sqrt\alpha}$ the dynamics converge to $dY = Y^2\,dt + \sqrt Y\,dW$ conditioned to explode.

## Sources

- Greg Ewing, Joachim Hermisson, Peter Pfaffelhuber, Johannes Rudolf, "Selective sweeps for recessive alleles and for other modes of dominance", *Journal of Mathematical Biology* 63 (2011), 399–431, <https://doi.org/10.1007/s00285-010-0382-4>; preprint arXiv:1005.5536, <https://doi.org/10.48550/arXiv.1005.5536>. Numbering of the arXiv version: Lemma 6.3 (Section 6), with Definition 6.1 for the limit process.
