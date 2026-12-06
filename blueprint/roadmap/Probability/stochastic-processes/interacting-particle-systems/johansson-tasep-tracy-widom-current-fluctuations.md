# Johansson's theorem: Tracy–Widom $F_2$ current fluctuations in step-initial TASEP

For Rost's totally asymmetric simple exclusion process started from the step configuration, the particle counts are exponential last-passage times, whose diagonal values have Tracy–Widom fluctuations on scale $N^{1/3}$.

Let $u(i, j)$, $(i, j) \in \mathbb{Z}_+^2$, be i.i.d. exponential random variables with parameter $1$, and let $H(M, N) = \max\{\sum_{(i,j) \in \pi} u(i, j) : \pi \in \Pi_{M,N}\}$ be the corresponding last-passage time over up-right paths $\pi$ from $(1, 1)$ to $(M, N)$. Then

$$
\lim_{N \to \infty} \mathbb{P}\left[\frac{H(N, N) - 4N}{2^{4/3} N^{1/3}} \le s\right] = F(s), \qquad s \in \mathbb{R},
$$

where $F(s) = \exp\bigl(-\int_s^\infty (x - s) q(x)^2\, dx\bigr)$ is the Tracy–Widom distribution and $q$ is the Hastings–McLeod solution of Painlevé II. Let $(\eta_k(t))_{k \in \mathbb{Z}}$ be Rost's exclusion process, with initial configuration $\mathbf{1}_{(-\infty, 0]}(k)$, in which a particle jumps with exponential rate $1$ one step to the right provided the site $k + 1$ is empty, and let $Y(k, t) = \sum_{j > k} \eta_j(t)$ be the number of particles to the right of $k$ at time $t$. Then for all $k \in \mathbb{Z}$, $m \ge 0$ and $t \ge 0$,

$$
\mathbb{P}[Y(k, t) \le m] = 1 - \mathbb{P}[H(m + k + 1, m + 1) \le t].
$$

## Depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Proof depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Expansion

Decompose Johansson's theorem into three integrable-probability stages:
1. **TASEP to exponential last-passage percolation bijection:** equate the particle jumping times $T(i, j)$ of particle $i$ to site $j - i$ with the max-plus recursion of directed last-passage percolation.
2. **RSK correspondence and Laguerre orthogonal polynomial ensemble:** prove that $H(N, N)$ has the exact distribution of the largest eigenvalue of the $N \times N$ complex Laguerre (Wishart) ensemble via Robinson–Schensted–Knuth.
3. **Steepest-descent Airy asymptotics:** derive convergence of the rescaled Laguerre determinantal kernel to the Airy kernel, yielding $F_2$.

## Sources

- K. Johansson, *Shape fluctuations and random matrices*, Comm. Math. Phys. 209 (2000), 437–476, arXiv:math/9903134, (1.17), Theorem 1.6 ((1.22) with $\gamma = 1$ and $a_N = d_N = 0$), and the identity before Corollary 1.7, [Springer](https://doi.org/10.1007/s002200050027).
- D. Romik, *The Surprising Mathematics of Longest Increasing Subsequences*, IMS Textbooks 4, Cambridge University Press (2015), Chapter 5, [Cambridge University Press](https://doi.org/10.1017/CBO9781139872003).
