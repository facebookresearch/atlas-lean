# The periodic normal distribution and its discretization

Let $\mathbb{T} = \mathbb{R}/\mathbb{Z}$, and for $x \in \mathbb{T}$ let $|x| \in [0, 1/2]$ be its distance from $0$: $|x| = x$ when the representative of $x$ in $[0, 1)$ is at most $1/2$, and $|x| = 1 - x$ otherwise. For $\beta > 0$, the periodic normal distribution $\Psi_\beta$ is the law on $\mathbb{T}$ of $Y \bmod 1$, where $Y$ is a real random variable with the [normal law](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md) of mean $0$ and standard deviation $\beta/\sqrt{2\pi}$.

For an integer $p \ge 2$ and a distribution $\varphi$ on $\mathbb{T}$, the discretization $\bar\varphi$ of $\varphi$ to $\mathbb{Z}_p$ is the distribution of $\lfloor p x \rceil \bmod p$ for $x$ drawn from $\varphi$, where $\lfloor y \rceil$ is the integer closest to $y$, the smaller one in case of a tie. For $e \in \mathbb{Z}_p$, $|e|$ is the distance of $e$ from $0$: $|e| = e$ if $e \in \{0, 1, \dots, \lfloor p/2 \rfloor\}$ and $|e| = p - e$ otherwise.

For a distribution $\varphi$ on $\mathbb{T}$ or on $\mathbb{Z}_p$ and an integer $k \ge 0$, $\varphi^{\star k}$ is the law of a sum of $k$ independent samples of $\varphi$, and $\varphi^{\star 0}$ is the point mass at $0$.

## Depends on

- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

None.

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1, whose numbering and pages are used: §2, the rounding $\lfloor x \rceil$, p. 12, the distribution $\Psi_\beta$, Eq. (7), p. 14, and the discretization, Eq. (8), p. 15; §5, p. 32, for the sums $\varphi^{\star k}$ and the distances $|\cdot|$ on $\mathbb{Z}_p$ and on $\mathbb{T}$. <https://arxiv.org/abs/2401.03703v1>
