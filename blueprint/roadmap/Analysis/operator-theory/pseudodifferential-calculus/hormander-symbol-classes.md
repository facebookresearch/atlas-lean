# Hörmander symbol classes $S^m_{\rho,\delta}$

Specializing the amplitude spaces on $U \times \mathbb{R}^N$ to $N = n$ ($U \subseteq \mathbb{R}^n$ open, $m \in \mathbb{R}$, either $0 < \rho \le 1$ and $0 \le \delta < 1$, or $\rho = \delta = 0$), the Hörmander symbol class $S^m_{\rho,\delta}(U \times \mathbb{R}^n)$ is a Fréchet space whose union over $m \in \mathbb{R}$ forms a filtered algebra.

Write $\langle \xi \rangle = (1 + |\xi|^2)^{1/2}$. A function $a \in C^\infty(U \times \mathbb{R}^n; \mathbb{C})$ belongs to $S^m_{\rho,\delta}(U \times \mathbb{R}^n)$ if for every compact $K \subseteq U$ and all multi-indices $\alpha, \beta \in \mathbb{N}^n$,

$$
p_{K,\alpha,\beta}(a) = \sup_{(x, \xi) \in K \times \mathbb{R}^n} \langle \xi \rangle^{-(m - \rho|\beta| + \delta|\alpha|)} |\partial_x^\alpha \partial_\xi^\beta a(x, \xi)| < \infty.
$$

Equipped with the countable family of seminorms $(p_{K_j, \alpha, \beta})$ over a compact exhaustion $(K_j)$ of $U$, $S^m_{\rho,\delta}(U \times \mathbb{R}^n)$ is a Fréchet space. The global uniform class $S^m_{\rho,\delta}(\mathbb{R}^n \times \mathbb{R}^n)$ replaces $K$ by all of $\mathbb{R}^n$, and matrix-valued classes $S^m_{\rho,\delta}(U \times \mathbb{R}^n; \mathbb{C}^{N \times N})$ require the same bounds entrywise. The smoothing class is

$$
S^{-\infty}(U \times \mathbb{R}^n) = \bigcap_{m \in \mathbb{R}} S^m_{\rho,\delta}(U \times \mathbb{R}^n),
$$

which is independent of $(\rho, \delta)$ whenever $\rho > 0$ and $\delta < 1$. Pointwise multiplication is bilinear and continuous as a map

$$
S^{m_1}_{\rho,\delta} \times S^{m_2}_{\rho,\delta} \longrightarrow S^{m_1 + m_2}_{\rho,\delta}.
$$

## Depends on

- [Phase functions and oscillatory integrals](../../distributions/oscillatory-integrals-and-kernels/phase-function-and-oscillatory-integral.md)

## Proof depends on

- [Phase functions and oscillatory integrals](../../distributions/oscillatory-integrals-and-kernels/phase-function-and-oscillatory-integral.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Definition 18.1.1 and Section 18.1, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
