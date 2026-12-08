# Forward-time central-space (FTCS) scheme for the periodic 1D heat equation

The forward-time central-space (FTCS) method discretizes the periodic one-dimensional heat equation $u_t = u_{xx}$ on $[0, 2\pi]$ by an explicit three-point stencil parameterized by the mesh ratio $r = \Delta t / \Delta x^2$.

Let $N \ge 2$ be an integer, set the uniform spatial step $\Delta x = 2\pi / N$ and grid points $x_j = j \Delta x$ for $j \in \mathbb{Z} / N\mathbb{Z}$ (identifying $x_{j+N} \equiv x_j$ on the $2\pi$-periodic torus), and let $\Delta t > 0$ be the time step with mesh ratio

$$
r = \frac{\Delta t}{\Delta x^2} > 0.
$$

Given periodic initial grid values $u^0 = (u_0^0, \dots, u_{N-1}^0) \in \mathbb{C}^N$, the FTCS scheme defines $u^n \in \mathbb{C}^N$ for $n \ge 0$ recursively by

$$
u_j^{n+1} = u_j^n + r \bigl(u_{j+1}^n - 2 u_j^n + u_{j-1}^n\bigr) = r u_{j-1}^n + (1 - 2r) u_j^n + r u_{j+1}^n \qquad (j \in \mathbb{Z} / N\mathbb{Z}),
$$

or in operator form $u^{n+1} = S_r u^n$, where $S_r = I + r D_2$ is the $N \times N$ real symmetric circulant update matrix and $(D_2 v)_j = v_{j+1} - 2 v_j + v_{j-1}$. Equip $\mathbb{C}^N$ with the discrete norms $\|v\|_{\ell^2_{\Delta x}} = (\Delta x \sum_{j=0}^{N-1} |v_j|^2)^{1/2}$ and $\|v\|_{\ell^\infty} = \max_{0 \le j < N} |v_j|$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*, SIAM, 2007](https://doi.org/10.1137/1.9780898717839), Section 9.1, pp. 183–184.
- [J. C. Strikwerda, *Finite Difference Schemes and Partial Differential Equations*, 2nd ed., SIAM, 2004](https://doi.org/10.1137/1.9780898717938), Section 6.3, pp. 139–142.
