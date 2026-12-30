# Regev's parameters make decryption errors negligible

For $\beta > 0$ let $\Psi_\beta$ be the distribution on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ of a normal random variable with mean $0$ and standard deviation $\beta/\sqrt{2\pi}$, reduced modulo $1$. For an integer $p \ge 2$ let $\bar\Psi_\beta$ be its discretization to $\mathbb{Z}_p$, the distribution of $\lfloor p x \rceil \bmod p$ for $x$ drawn from $\Psi_\beta$, where $\lfloor y \rceil$ is the integer closest to $y$, the smaller one in case of a tie. A function $\delta(n)$ is [negligible](../../security-games/asymptotic-security/negligible-adv.md) if $n^c \delta(n) \to 0$ as $n \to \infty$ for every constant $c > 0$.

Fix a constant $\varepsilon > 0$ and, for every $n$, take a prime $p = p(n)$ with $n^2 \le p \le 2n^2$, the number of samples $m = (1 + \varepsilon)(n + 1)\log_2 p$ (rounded up to an integer) and the error distribution $\chi = \bar\Psi_{\alpha(n)}$, where $\alpha(n)\sqrt{n}\,\log n \to 0$ as $n \to \infty$. Then there is a negligible function $\delta(n)$ such that, for every $k \in \{0, 1, \dots, m\}$, a sample $e$ of the distribution $\chi^{\star k}$ of a sum of $k$ independent samples of $\chi$ satisfies $|e| < \lfloor p/2 \rfloor / 2$ with probability greater than $1 - \delta(n)$, where $|e|$ is the distance of $e$ from $0$ in $\mathbb{Z}_p$: $|e| = e$ if $e \le \lfloor p/2 \rfloor$ and $|e| = p - e$ otherwise. By the [bound on the decryption error](regev-decryption-error.md), [Regev's cryptosystem](regev-lwe-cryptosystem.md) with these parameters therefore decrypts each encrypted bit correctly with probability at least $1 - \delta(n)$.

## Depends on

- [Regev's LWE public-key cryptosystem](regev-lwe-cryptosystem.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)
- [The periodic normal distribution and its discretization](periodic-normal-distribution-and-its-discretization.md)

## Proof depends on

- [Discretizing samples one at a time moves their sum by at most their number](discretizing-samples-one-at-a-time.md)
- [The number of samples of Regev's cryptosystem is below p/32](regev-samples-below-p-over-32.md)
- [Sums of independent periodic normal samples](sums-of-periodic-normal-samples.md): the law of the sum of the $k$ undiscretized samples
- [Scaling a real Gaussian law](../../../../Probability/markov-chains/autoregressive-processes/spectral-analysis-of-stationary-series/scaling-a-real-gaussian-law.md): the reduction to the standard normal law and its symmetry
- [Standard-normal upper-tail bound](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-real-ioi-le-half-exp.md): the tail beyond $1/16$
- [Decryption error of Regev's cryptosystem](regev-decryption-error.md)

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1, whose numbering and pages are used: the choice of parameters at the start of §5, p. 31, where $m$ is written $(1 + \varepsilon)(n + 1)\log p$; Claim 5.2 and its proof, p. 32, combined there with Lemma 5.1; for the notation, §2: $\lfloor y \rceil$ and negligible functions, p. 12, the distribution $\Psi_\beta$, Eq. (7), p. 14, and the discretization, Eq. (8), p. 15. <https://arxiv.org/abs/2401.03703v1>
