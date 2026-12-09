# Variational spectral-concentration optimality and tridiagonal commutation of DPSS

The $k$-th Slepian taper maximizes in-band spectral energy concentration in $[-W, W]$ over all finite-length sequences orthogonal to the previous $k$ tapers, uniquely up to a nonzero scalar factor, and the Toeplitz concentration matrix commutes with an unreduced symmetric tridiagonal matrix guaranteeing simple eigenvalues.

**Theorem (Slepian 1978).** Let $N \ge 1$ and $W \in (0, 1/2)$. For any nonzero sequence $h = (h_0, \dots, h_{N-1})^{\mathsf{T}} \in \mathbb{R}^N$ with discrete-time Fourier transform $H(f) = \sum_{n=0}^{N-1} h_n e^{-2\pi i f n}$, define its in-band spectral concentration ratio

$$
\beta^2(h; W) = \frac{\int_{-W}^{W} |H(f)|^2\,df}{\int_{-1/2}^{1/2} |H(f)|^2\,df}.
$$

Then:

1. **Rayleigh quotient and strict bounds:** $\beta^2(h; W) = \dfrac{h^{\mathsf{T}} T(N, W) h}{h^{\mathsf{T}} h} \in (0, 1)$, so $T(N, W)$ is strictly positive definite with every eigenvalue in $(0, 1)$.

2. **Commuting tridiagonal matrix and simplicity:** Let $M(N, W) \in \mathbb{R}^{N \times N}$ be the symmetric tridiagonal matrix with diagonal entries $M_{n,n} = \bigl(\frac{N - 1}{2} - n\bigr)^2 \cos(2\pi W)$ ($0 \le n \le N - 1$) and strictly positive off-diagonal entries $M_{n,n+1} = M_{n+1,n} = \frac{(n + 1)(N - 1 - n)}{2}$ ($0 \le n \le N - 2$). Then $T(N, W) M(N, W) = M(N, W) T(N, W)$, so $M(N, W)$ and $T(N, W)$ share an orthonormal eigenbasis of unique (up to sign) eigenvectors of $M(N, W)$; moreover, by Slepian's discrete Sturm oscillation-count and positivity argument, every eigenvalue of $T(N, W)$ is **simple** and strictly ordered: $1 > \lambda_0(N, W) > \lambda_1(N, W) > \dots > \lambda_{N-1}(N, W) > 0$.

3. **Sequential variational optimality:** For every $k \in \{0, \dots, N - 1\}$, $v^{(k)}(N, W)$ is the unique (up to sign) maximizer of $\beta^2(h; W)$ over unit-norm $h \in \mathbb{R}^N$ orthogonal to $v^{(0)}, \dots, v^{(k-1)}$, attaining $\beta^2(v^{(k)}; W) = \lambda_k(N, W)$.

**Proof sketch.** Parseval's identity gives $\int_{-1/2}^{1/2} |H(f)|^2\,df = \|h\|_2^2$, while expanding $|H(f)|^2$ and integrating termwise over $[-W, W]$ produces $h^{\mathsf{T}} T(N, W) h$; since a nonzero trigonometric polynomial $H$ has only finitely many zeros, $0 < \int_{-W}^W |H|^2 < \int_{-1/2}^{1/2} |H|^2$. Direct entrywise algebra on the sinc kernel verifies $T M = M T$. Because $M$ is unreduced symmetric tridiagonal, its eigenvalues are simple, so $T$ is diagonalized by the unique eigenbasis of $M$. Slepian's oscillation theorem (Slepian 1978, Section 2.2) proves that the $k$-th eigenvector of $M$ has exactly $k$ sign changes and that $\lambda_k$ strictly decreases with $k$. Courant–Fischer variational characterization of eigenvalues then yields part 3.

## Depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)
- [Rayleigh form of an operator](../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/rayleigh-form.md)

## Proof depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)
- [Rayleigh form of an operator](../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/rayleigh-form.md)
- [The k-th eigenvector attains the Rayleigh bound on the head](../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-eigenvector-mem-head.md)
- [Parseval's identity on the circle](../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Sources

- D. Slepian, "Prolate spheroidal wave functions, Fourier analysis, and uncertainty — V: The discrete case", *Bell System Technical Journal* 57(5) (1978), 1371–1430, Sections 2.1–2.2, Equations (13)–(16), [doi:10.1002/j.1538-7305.1978.tb02104.x](https://doi.org/10.1002/j.1538-7305.1978.tb02104.x).
- D. B. Percival and A. T. Walden, *Spectral Analysis for Physical Applications*, Cambridge University Press, 1993, Section 8.3, [doi:10.1017/CBO9780511622762](https://doi.org/10.1017/CBO9780511622762).
