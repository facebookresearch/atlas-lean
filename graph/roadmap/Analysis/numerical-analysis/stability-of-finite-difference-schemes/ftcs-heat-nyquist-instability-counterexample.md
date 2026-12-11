# Nyquist-mode instability counterexample for periodic 1D FTCS at r = 3/4

Dropping the stability hypothesis $r \le 1/2$ destroys convergence despite $O(\Delta t + \Delta x^2)$ local consistency: at $r = 3/4$, the alternating Nyquist mode $u_j^0 = (-1)^j$ has amplification factor $G(\pi) = -2$ and explodes exponentially as $2^n$.

Consider the periodic 1D FTCS scheme on an even grid of $N = 2M \ge 2$ points ($\Delta x = 2\pi / N$) with mesh ratio $r = 3/4 > 1/2$, and initialize with the Nyquist mode $u_j^0 = (-1)^j = e^{i \pi j}$ (wavenumber $k = N / 2$, normalized frequency $\xi = k \Delta x = \pi$). Then:

1. (**Exact amplification factor at $\xi = \pi$**)

$$
G(\pi) = 1 - 4 r \sin^2\!\Bigl(\frac{\pi}{2}\Bigr) = 1 - 4\Bigl(\frac{3}{4}\Bigr)(1) = -2;
$$

2. (**Exact closed-form blow-up**) for every integer $n \ge 0$ and every $j \in \mathbb{Z} / N\mathbb{Z}$,

$$
u_j^n = (-2)^n (-1)^j,
$$

so

$$
\|u^n\|_{\ell^\infty} = 2^n \|u^0\|_{\ell^\infty} = 2^n \longrightarrow \infty, \qquad \|u^n\|_{\ell^2_{\Delta x}} = 2^n \|u^0\|_{\ell^2_{\Delta x}} = \sqrt{2\pi}\, 2^n \longrightarrow \infty
$$

as $n \to \infty$. At any fixed final time $T > 0$, reaching $t_n \approx T$ requires $n = \lfloor T / \Delta t \rfloor = \lfloor T N^2 / (3 \pi^2) \rfloor$ steps, so the error grows super-exponentially in $N$ as $2^{\lfloor T N^2 / (3\pi^2) \rfloor}$ even though the scheme retains $O(\Delta t + \Delta x^2)$ local consistency, verifying sharpness of the stability condition $r \le 1/2$ in Lax–Richtmyer equivalence.

## Depends on

- [Forward-time central-space (FTCS) scheme for the periodic 1D heat equation](periodic-1d-heat-ftcs-scheme.md)
- [Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS](ftcs-heat-fourier-amplification-and-stability.md)
- [Local truncation error and Lax–Richtmyer convergence of periodic 1D FTCS](ftcs-heat-consistency-and-lax-richtmyer-convergence.md)

## Proof depends on

- [Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS](ftcs-heat-fourier-amplification-and-stability.md)
- [Local truncation error and Lax–Richtmyer convergence of periodic 1D FTCS](ftcs-heat-consistency-and-lax-richtmyer-convergence.md)

## Sources

- [R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*, SIAM, 2007](https://doi.org/10.1137/1.9780898717839), Section 9.6, pp. 192–195.
- [J. C. Strikwerda, *Finite Difference Schemes and Partial Differential Equations*, 2nd ed., SIAM, 2004](https://doi.org/10.1137/1.9780898717938), Section 6.3, pp. 140–142.
