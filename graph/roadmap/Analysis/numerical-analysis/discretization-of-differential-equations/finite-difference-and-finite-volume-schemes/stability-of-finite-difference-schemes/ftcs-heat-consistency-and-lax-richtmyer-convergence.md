# Local truncation error and Lax–Richtmyer convergence of periodic 1D FTCS

The periodic 1D FTCS scheme has $O(\Delta t + \Delta x^2)$ local truncation error for smooth heat-equation solutions and converges in $\ell^2_{\Delta x}$ and $\ell^\infty$ at rate $O(\Delta t + \Delta x^2)$ whenever $r = \Delta t / \Delta x^2 \le 1/2$.

Let $u$ be a periodic solution of $u_t = u_{xx}$ on $[0, 2\pi] \times [0, T]$ that is $C^2$ in $t$ and $C^4$ in $x$, and let $U_j^n = u(x_j, t_n)$ with $t_n = n \Delta t \le T$.

1. (**Local truncation error**) Define the local truncation error $\tau_j^n = (U_j^{n+1} - U_j^n)/\Delta t - (U_{j+1}^n - 2 U_j^n + U_{j-1}^n)/\Delta x^2$. Expanding by Taylor's theorem in $t$ and $x$ yields

$$
\tau_j^n = \frac{\Delta t}{2} u_{tt}(x_j, t_n) - \frac{\Delta x^2}{12} u_{xxxx}(x_j, t_n) + o(\Delta t + \Delta x^2),
$$

and quantitatively $|\tau_j^n| \le \frac{1}{2} \Delta t \|u_{tt}\|_\infty + \frac{1}{12} \Delta x^2 \|u_{xxxx}\|_\infty$. Thus FTCS is consistent of order $O(\Delta t + \Delta x^2)$ (and $O(\Delta x^2)$ at any fixed $r > 0$, even when $r > 1/2$).

2. (**Global convergence for $r \le 1/2$**) Let $u^n$ be the FTCS iterate with $u_j^0 = u(x_j, 0)$ and let $e^n = u^n - U^n$. Then $e^{n+1} = S_r e^n - \Delta t \, \tau^n$. When $r \le 1/2$, $\|S_r\|_{\ell^\infty} = \|S_r\|_{\ell^2_{\Delta x}} = 1$, so for all $0 \le n \Delta t \le T$:

$$
\|u^n - U^n\|_{\ell^\infty} \le T \Bigl( \frac{\Delta t}{2} \|u_{tt}\|_\infty + \frac{\Delta x^2}{12} \|u_{xxxx}\|_\infty \Bigr), \qquad \|u^n - U^n\|_{\ell^2_{\Delta x}} \le \sqrt{2\pi}\, T \Bigl( \frac{\Delta t}{2} \|u_{tt}\|_\infty + \frac{\Delta x^2}{12} \|u_{xxxx}\|_\infty \Bigr).
$$

Equivalently, embedding $\mathbb{C}^N$ into $L^2(\mathbb{T})$ as piecewise-constant grid functions, convergence follows from consistency and stability by the Lax–Richtmyer equivalence theorem.

## Depends on

- [Forward-time central-space (FTCS) scheme for the periodic 1D heat equation](periodic-1d-heat-ftcs-scheme.md)
- [Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS](ftcs-heat-fourier-amplification-and-stability.md)
- [Lax equivalence theorem](lax-equivalence-theorem.md)

## Proof depends on

- [Exact Fourier amplification factor and L²/L∞ stability of periodic 1D FTCS](ftcs-heat-fourier-amplification-and-stability.md)
- [Lax equivalence theorem](lax-equivalence-theorem.md)
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- [R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*, SIAM, 2007](https://doi.org/10.1137/1.9780898717839), Section 9.1, p. 183, and Section 9.5, pp. 189–192.
- [J. C. Strikwerda, *Finite Difference Schemes and Partial Differential Equations*, 2nd ed., SIAM, 2004](https://doi.org/10.1137/1.9780898717938), Section 6.3, pp. 140–142.
