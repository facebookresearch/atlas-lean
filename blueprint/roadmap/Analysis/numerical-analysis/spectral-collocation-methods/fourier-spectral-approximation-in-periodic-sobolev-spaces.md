# Fourier spectral projection and interpolation estimates in periodic Sobolev spaces

Both the truncated Fourier projection and trigonometric interpolation converge faster than any fixed algebraic power of $1/N$ for smooth periodic functions, achieving $O(N^{\ell - s})$ accuracy in $H^\ell(\mathbb{T})$ for data in $H^s(\mathbb{T})$.

Let $N \ge 2$ be even, and let $P_N u(x) = \sum_{k = -N/2}^{N/2 - 1} \hat{u}_k e^{i k x}$ and $I_N u(x) = \sum_{k = -N/2}^{N/2 - 1} \tilde{u}_k e^{i k x}$ be the truncated Fourier projection and equispaced trigonometric interpolant on $\mathbb{T} = [0, 2\pi)$. Equip the periodic Sobolev space $H^s(\mathbb{T})$ ($s \ge 0$) with seminorm $|u|_{H^s(\mathbb{T})}^2 = 2\pi \sum_{k \in \mathbb{Z}} |k|^{2s} |\hat{u}_k|^2$.

1. (**Fourier projection bound**) For all real $0 \le \ell \le s$ and every $u \in H^s(\mathbb{T})$,

$$
|u - P_N u|_{H^\ell(\mathbb{T})} \le \Bigl(\frac{N}{2}\Bigr)^{\ell - s} |u|_{H^s(\mathbb{T})}.
$$

2. (**Trigonometric interpolation bound**) For all real $s > 1 / 2$ and $0 \le \ell \le s$, there exists $C = C(s) > 0$ independent of $N$ such that for every $u \in H^s(\mathbb{T})$,

$$
\|u - I_N u\|_{H^\ell(\mathbb{T})} \le C \, N^{\ell - s} |u|_{H^s(\mathbb{T})}.
$$

In particular, if $u \in C^\infty(\mathbb{T})$, the error decays faster than $N^{-m}$ for every $m > 0$ (spectral accuracy), and if $u$ extends analytically and is bounded on the horizontal strip $|\operatorname{Im} z| < \alpha$ (or for every $\varepsilon > 0$ when analytic on the strip), then $\|u - I_N u\|_{L^2(\mathbb{T})} = O(e^{-\alpha N / 2})$ (respectively $O(e^{-(\alpha - \varepsilon) N / 2})$). The interpolation proof bounds the aliasing error $\|P_N u - I_N u\|_{H^\ell}$ via Cauchy–Schwarz using $\sum_{m \ne 0} |k + mN|^{-2s} \le C(s) N^{-2s}$ for $s > 1/2$.

## Depends on

- [Periodic Fourier spectral interpolation, differentiation and aliasing identity](periodic-fourier-spectral-differentiation-and-aliasing.md)

## Proof depends on

- [Periodic Fourier spectral interpolation, differentiation and aliasing identity](periodic-fourier-spectral-differentiation-and-aliasing.md)

## Sources

- [C. Canuto, M. Y. Hussaini, A. Quarteroni, and T. A. Zang, *Spectral Methods: Fundamentals in Single Domains*, Springer, 2006](https://doi.org/10.1007/978-3-540-30726-6), Section 5.1.2, p. 269, and Section 5.1.3, p. 272.
