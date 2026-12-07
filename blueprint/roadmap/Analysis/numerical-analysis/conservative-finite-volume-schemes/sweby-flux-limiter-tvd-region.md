# Sweby's flux-limiter TVD region for high-resolution advection schemes

Blending a first-order upwind flux with a second-order Lax–Wendroff flux through a slope-ratio limiter $\phi(r)$ produces a TVD scheme under CFL $\nu \le 1$ whenever $\phi$ lies inside Sweby's piecewise-linear admissible region, achieving second-order accuracy away from extrema when $\phi(1) = 1$ and $\phi$ is Lipschitz near $r = 1$.

For linear advection $u_t + a u_x = 0$ ($a > 0$) with Courant number $0 \le \nu = a \Delta t / \Delta x \le 1$, consider the flux-limited conservative scheme

$$
U_j^{n+1} = U_j^n - \nu (U_j^n - U_{j-1}^n) - \frac{\nu (1 - \nu)}{2} \Bigl( \phi(r_{j+1/2}) (U_{j+1}^n - U_j^n) - \phi(r_{j-1/2}) (U_j^n - U_{j-1}^n) \Bigr),
$$

where the consecutive-gradient ratio is $r_{j+1/2} = (U_j^n - U_{j-1}^n) / (U_{j+1}^n - U_j^n)$ (setting $\phi(r_{j+1/2})(U_{j+1}^n - U_j^n) = 0$ when $U_{j+1}^n = U_j^n$). If the limiter function $\phi : \mathbb{R} \to \mathbb{R}$ satisfies Sweby's TVD bounds

$$
\phi(r) = 0 \quad (r \le 0), \qquad 0 \le \phi(r) \le \min(2r, 2) \quad (r > 0),
$$

then the scheme satisfies Harten's incremental conditions with $C_{j+1/2} = 0$ and $0 \le D_{j-1/2} = \nu + \frac{\nu(1 - \nu)}{2} (\phi(r_{j+1/2}) / r_{j+1/2} - \phi(r_{j-1/2})) \le 1$ (with the convention $\phi(r) / r := 0$ for $r \le 0$), and is therefore TVD for every $0 \le \nu \le 1$. Moreover, imposing the second-order Sweby sub-region $\min(r, 1) \le \phi(r) \le \max(r, 1)$ with $\phi(1) = 1$ and $\phi$ Lipschitz continuous in a neighborhood of $r = 1$ (encompassing minmod, van Leer, and superbee limiters) gives second-order accuracy away from local extrema.

## Depends on

- [Harten's theorem for total-variation-diminishing incremental schemes](harten-tvd-sufficient-condition.md)
- [Godunov's order barrier for linear monotone schemes](../stability-of-finite-difference-schemes/godunov-order-barrier-for-linear-monotone-schemes.md)
- [CFL condition: numerical domain of dependence must contain the true one](../cfl-condition-numerical-domain-of-dependence-must-contain-th.md)

## Proof depends on

- [Harten's theorem for total-variation-diminishing incremental schemes](harten-tvd-sufficient-condition.md)

## Sources

- [P. K. Sweby, High resolution schemes using flux limiters for hyperbolic conservation laws, *SIAM J. Numer. Anal.* 21 (1984), 995–1011](https://doi.org/10.1137/0721062), Theorems 2.1 and 2.2, pp. 997–1003.
- [R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press, 2002](https://doi.org/10.1017/CBO9780511791253), Section 6.12, pp. 115–119.
