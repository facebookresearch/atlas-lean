# Exponential martingale of a spectrally negative Lévy process

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Laplace exponent $\psi$, laws $P_x$ and filtration $(\mathcal F_t)$, and let $c \ge 0$. Then $M_t = e^{c(X_t - x) - \psi(c)t}$, $t \ge 0$, is a $P_x$-martingale with respect to $(\mathcal F_t)$, and $E_x[M_t] = 1$.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$, $\psi$ and $P_x$.

## Proof depends on

- [Exponential moments of a spectrally negative Lévy process](exponential-moments-of-a-spectrally-negative-levy-process.md): $E[e^{cX_t}] = e^{t\psi(c)}$, so $M_t$ is integrable with mean $1$. For $s \le t$, $M_t = M_s\, e^{c(X_t - X_s) - \psi(c)(t - s)}$, and the second factor is independent of $\mathcal F_s$ with mean $1$ by stationary independent increments, so $E_x[M_t \mid \mathcal F_s] = M_s$.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "Exponential change of measure", equation (2.2) (the right-hand side is a martingale by stationary independent increments and (1.2)).
- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3 (the exponential martingale defining the change of measure before relation (1)).
