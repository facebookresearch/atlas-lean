# Johansson's theorem: Tracy–Widom fluctuations of exponential last-passage percolation

The diagonal last-passage time through i.i.d. exponential weights grows like $4N$ with fluctuations of order $N^{1/3}$ whose limit law is the Tracy–Widom distribution.

Let $u(i, j)$, $(i, j) \in \mathbb{Z}_+^2$, be i.i.d. exponential random variables with parameter $1$, and let $H(M, N) = \max\{\sum_{(i,j) \in \pi} u(i, j) : \pi \in \Pi_{M,N}\}$ be the corresponding last-passage time over up-right paths $\pi$ from $(1, 1)$ to $(M, N)$. Then

$$
\lim_{N \to \infty} \mathbb{P}\left[\frac{H(N, N) - 4N}{2^{4/3} N^{1/3}} \le s\right] = F(s), \qquad s \in \mathbb{R},
$$

where $F(s) = \exp\bigl(-\int_s^\infty (x - s) q(x)^2\, dx\bigr)$ is the Tracy–Widom distribution and $q$ is the Hastings–McLeod solution of Painlevé II.

## Depends on

- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)

## Proof depends on

- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)

## Expansion

Decompose Johansson's theorem into two integrable-probability stages:
1. **RSK correspondence and Laguerre orthogonal polynomial ensemble:** prove that $H(N, N)$ has the exact distribution of the largest eigenvalue of the $N \times N$ complex Laguerre (Wishart) ensemble via Robinson–Schensted–Knuth.
2. **Steepest-descent Airy asymptotics:** derive convergence of the rescaled Laguerre determinantal kernel to the Airy kernel, yielding $F_2$.

## Sources

- K. Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, arXiv:math/9903134, (1.17) and Theorem 1.6 ((1.22) with $\gamma = 1$ and $a_N = d_N = 0$), [Springer](https://doi.org/10.1007/s002200050027).
- D. Romik, *The Surprising Mathematics of Longest Increasing Subsequences*, IMS Textbooks 4, Cambridge University Press (2015), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9781139872003).
