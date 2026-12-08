# Length of the recessive sweep

This page gives the mean and the variance of the length of a sweep of a completely recessive beneficial allele, from its appearance to its fixation, in the diffusion limit of a diploid Wright–Fisher population as selection becomes strong.

In a diploid Wright–Fisher population of size $N$, a beneficial allele $B$ has genotype fitnesses $BB : Bb : bb = 1+s : 1+sh : 1$ with dominance $h \in [0,1]$. As $N \to \infty$, $s \to 0$ with $2Ns \to \alpha$, its frequency converges to the diffusion

$$dX = \alpha\big(h + X(1-2h)\big)X(1-X)\,dt + \sqrt{X(1-X)}\,dW,$$

where $W$ is a standard Brownian motion. For $h = 0$ this is $dX = \alpha X^2(1-X)\,dt + \sqrt{X(1-X)}\,dW$. Let $T_0$ and $T_1$ be the first times at which $X$ hits $0$ and $1$, and write $\mathbb P_x$ for the law of $X$ started at $x$. Let $X^*$ be this diffusion started at $0$ and conditioned to hit $1$ (on the event $T_1 < T_0$), and $T^*$ its fixation time (the length of the sweep, in diffusion time units). Write $\mathbb E_0$ and $\mathrm{Var}_0$ for expectation and variance with $X^*$ started at $0$, and $\approx$ for asymptotic equivalence as $\alpha \to \infty$ (the ratio of the two sides tends to $1$). Let $c_{\mathrm{cat}} = \sum_{k \ge 0} (-1)^k/(2k+1)^2 \approx 0.916$ be Catalan's constant. A co-dominant sweep is one with $h = 1/2$.

**Theorem (recessive sweep, $h = 0$).** For $h = 0$,

$$\mathbb E_0[T^*] - \frac{4 c_{\mathrm{cat}}}{\sqrt\pi}\cdot\frac{1}{\sqrt\alpha} \approx \frac{3\log\alpha}{2\alpha}, \qquad \mathrm{Var}_0[T^*] \approx \frac{c}{\alpha},$$

with $4c_{\mathrm{cat}}/\sqrt\pi \approx 2.067$ and some $0 < c < \infty$. So a recessive sweep lasts of order $\sqrt{N/s}$ generations rather than the $\log(Ns)/s$ of a co-dominant sweep.

## Depends on

None.

## Proof depends on

- [Rescaled recessive sweep path limit](rescaled-recessive-sweep-path-limit.md)

## Expansion

The conditioned diffusion $X^*$ has drift $\alpha(h + X(1-2h))X(1-X) + X(1-X)\,\partial_x\log\mathbb P_x[T_1 < T_0]$. For $h = 0$ the drift near $0$ is quadratic, and under the scaling $Y_t = \sqrt\alpha\,X_{t/\sqrt\alpha}$ the dynamics converge to $dY = Y^2\,dt + \sqrt Y\,dW$ conditioned to explode. The expected explosion time of this limit evaluates to $4c_{\mathrm{cat}}/\sqrt\pi$ through an explicit Green-function integral, giving the $1/\sqrt\alpha$ leading term.

## Sources

- Greg Ewing, Joachim Hermisson, Peter Pfaffelhuber, Johannes Rudolf, "Selective sweeps for recessive alleles and for other modes of dominance", *Journal of Mathematical Biology* 63 (2011), 399–431, <https://doi.org/10.1007/s00285-010-0382-4>; preprint arXiv:1005.5536, <https://doi.org/10.48550/arXiv.1005.5536>. Numbering of the arXiv version: Theorem 1 (Section 3).
