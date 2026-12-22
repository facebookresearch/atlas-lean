# Unconditional L² stability and second-order convergence of Crank–Nicolson

Applying the trapezoidal rule in time to the spatially centered periodic 1D heat equation yields the Crank–Nicolson scheme, which is unconditionally $\ell^2_{\Delta x}$-stable for all $r > 0$ and second-order accurate in both time and space.

On the periodic grid $x_j = 2\pi j / N$ ($N \ge 2$, $\Delta x = 2\pi / N$, $r = \Delta t / \Delta x^2 > 0$), the Crank–Nicolson scheme solves

$$
\bigl(I - \tfrac{r}{2} D_2\bigr) u^{n+1} = \bigl(I + \tfrac{r}{2} D_2\bigr) u^n,
$$

where $(D_2 v)_j = v_{j+1} - 2 v_j + v_{j-1}$. Then:

1. (**Invertibility and exact Fourier symbol**) $I - \frac{r}{2} D_2$ is strictly diagonally dominant and symmetric positive definite for every $r > 0$, and each Fourier mode $e^{i k x_j}$ ($\xi = k \Delta x$) has amplification factor

$$
G_{\mathrm{CN}}(\xi) = \frac{1 - 2 r \sin^2(\xi / 2)}{1 + 2 r \sin^2(\xi / 2)} \in (-1, 1] \qquad \text{for all } \xi \in [-\pi, \pi] \text{ and all } r > 0;
$$

2. (**Unconditional $\ell^2$ stability and $O(\Delta t^2 + \Delta x^2)$ convergence**) $\|u^n\|_{\ell^2_{\Delta x}} \le \|u^0\|_{\ell^2_{\Delta x}}$ for all $n \ge 0$ and all $r > 0$; for periodic heat solutions that are $C^3$ in $t$, $C^4$ in $x$, with bounded $u_{xxtt}$, the local truncation error centered at $t_{n+1/2}$ is $O(\Delta t^2 + \Delta x^2)$, yielding global $\ell^2_{\Delta x}$ convergence of order $O(\Delta t^2 + \Delta x^2)$ without any parabolic step-size restriction.

For $r \le 1$, all coefficients of $I + \frac{r}{2} D_2$ are nonnegative and the inverse of $I - \frac{r}{2} D_2$ is entrywise positive, guaranteeing the discrete maximum principle; for large $r$, $G_{\mathrm{CN}}(\pi) = (1 - 2r) / (1 + 2r) \to -1$, causing weakly damped high-frequency sign oscillations.

## Depends on

- [Forward-time central-space (FTCS) scheme for the periodic 1D heat equation](periodic-1d-heat-ftcs-scheme.md)
- [Von Neumann stability criterion](von-neumann-stability-criterion.md)
- [Lax equivalence theorem](lax-equivalence-theorem.md)

## Proof depends on

- [Von Neumann stability criterion](von-neumann-stability-criterion.md)
- [Lax equivalence theorem](lax-equivalence-theorem.md)
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- [R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*, SIAM, 2007](https://doi.org/10.1137/1.9780898717839), Section 9.2, pp. 184–186, and Section 9.6, pp. 192–195.
- [J. C. Strikwerda, *Finite Difference Schemes and Partial Differential Equations*, 2nd ed., SIAM, 2004](https://doi.org/10.1137/1.9780898717938), Section 6.3, pp. 142–145.
