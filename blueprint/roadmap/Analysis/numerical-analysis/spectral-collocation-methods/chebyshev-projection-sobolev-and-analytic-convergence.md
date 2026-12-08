# Chebyshev spectral projection and interpolation estimates in weighted Sobolev spaces

For nonperiodic functions on $[-1, 1]$, Chebyshev $L^2_w$-projection and Chebyshev–Gauss–Lobatto interpolation achieve spectral convergence in Chebyshev-weighted Sobolev spaces without requiring periodicity.

Let $w(x) = (1 - x^2)^{-1/2}$ be the Chebyshev weight on $(-1, 1)$, and let $H^s_w(-1, 1)$ denote the weighted Sobolev space with norm $\|u\|_{H^s_w}^2 = \sum_{k=0}^s \int_{-1}^1 |u^{(k)}(x)|^2 w(x)\,dx$. Let $P_N^C : L^2_w(-1, 1) \to \mathcal{P}_N$ be the $L^2_w$-orthogonal Chebyshev projection and let $I_N^C u \in \mathcal{P}_N$ be the polynomial interpolant at the Chebyshev–Gauss–Lobatto points $x_j = \cos(\pi j / N)$ ($0 \le j \le N$). For every integer $s \ge 1$ and $0 \le \ell \le s$, there exists $C = C(s, \ell) > 0$ independent of $N \ge 1$ such that for all $u \in H^s_w(-1, 1)$:

1. (**Weighted Sobolev projection bounds**)

$$
\|u - P_N^C u\|_{L^2_w(-1, 1)} \le C \, N^{-s} \|u\|_{H^s_w(-1, 1)}, \qquad \|u - P_N^C u\|_{H^\ell_w(-1, 1)} \le C \, N^{2\ell - s} \|u\|_{H^s_w(-1, 1)} \quad (\ell \ge 1);
$$

2. (**Chebyshev–Gauss–Lobatto interpolation bounds**)

$$
\|u - I_N^C u\|_{L^2_w(-1, 1)} \le C \, N^{-s} \|u\|_{H^s_w(-1, 1)}, \qquad \|u - I_N^C u\|_{H^1_w(-1, 1)} \le C \, N^{1 - s} \|u\|_{H^s_w(-1, 1)}.
$$

The $L^2_w$ bounds reduce directly to periodic Fourier bounds under $x = \cos \theta$, while higher-order $H^\ell_w$ bounds follow from weighted Chebyshev/Jacobi derivative identities and inverse estimates. For functions analytic on an open Bernstein ellipse, geometric $L^\infty$ convergence is covered separately by the existing Chebyshev analytic interpolation bound.

## Depends on

- [Chebyshev spectral differentiation matrix](chebyshev-spectral-differentiation-matrix.md)
- [Aliasing of Chebyshev polynomials at the Chebyshev points](../../approximation-theory/chebyshev-series-and-interpolation/cheb-interp-t-of-mod-eq.md)

## Proof depends on

- [Fourier spectral projection and interpolation estimates in periodic Sobolev spaces](fourier-spectral-approximation-in-periodic-sobolev-spaces.md)
- [Aliasing of Chebyshev polynomials at the Chebyshev points](../../approximation-theory/chebyshev-series-and-interpolation/cheb-interp-t-of-mod-eq.md)

## Sources

- [C. Canuto, M. Y. Hussaini, A. Quarteroni, and T. A. Zang, *Spectral Methods: Fundamentals in Single Domains*, Springer, 2006](https://doi.org/10.1007/978-3-540-30726-6), Sections 5.5.2–5.5.3, equations (5.5.14), (5.5.22), and (5.5.23), pp. 295–297.
