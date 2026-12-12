# Nondimensional Turing conditions and the critical diffusion ratio

Linearize a two-species system $u_t = D_u u_{xx} + f(u, v)$, $v_t = D_v v_{xx} + g(u, v)$ at a homogeneous steady state with Jacobian sign structure $f_u, f_v > 0$ and $g_u, g_v < 0$. Rescaling time by $1/f_u$, space by $\sqrt{D_u / f_u}$ and the perturbations so that $f_u [u] = f_v [v]$ gives

$$u_t = u_{xx} + u + v, \qquad v_t = D v_{xx} - F u - G v,$$

with $F = |g_u| f_v / f_u^2$, $G = |g_v| / f_u$ and $D = D_v / D_u$, all positive. A Fourier mode $e^{ikx}$, $k \in \mathbb R$, evolves under $J - k^2\operatorname{diag}(1, D)$ with $J = \begin{pmatrix} 1 & 1 \\ -F & -G \end{pmatrix}$. **Continuous wavenumbers.** The steady state is stable without diffusion ($J$ has both eigenvalues in the open left half-plane) and some real wavenumber $k$ has a mode with a positive eigenvalue if and only if

$$F > G > 1 \qquad \text{and} \qquad D - G > 2\sqrt{D (F - G)}.$$

The unstable wavenumbers then form the band $k_-^2 < k^2 < k_+^2$, where $k_\pm^2 = \bigl(D - G \pm \sqrt{(D - G)^2 - 4D(F - G)}\bigr)/(2D)$ are the roots of $h(k^2) = \det\bigl(J - k^2\operatorname{diag}(1, D)\bigr) = Dk^4 - (D - G)k^2 + (F - G)$.

**Finite domain.** On a bounded interval $[0, L]$, $L > 0$ (length in the rescaled space variable), with Neumann boundary conditions the available wavenumbers are $k = n\pi/L$, $n = 0, 1, 2, \dots$, where $n = 0$ is the homogeneous mode. The steady state is stable without diffusion and some Neumann mode $k = n\pi/L$ with $n \ge 1$ is unstable if and only if $F > G > 1$, $D - G > 2\sqrt{D(F - G)}$, and $k_-^2 < (n\pi/L)^2 < k_+^2$ for some integer $n \ge 1$. On every short enough interval, for any $F, G, D > 0$, no Neumann mode with $n \ge 1$ is unstable.

Given $F > G > 1$, the condition $D - G > 2\sqrt{D (F - G)}$ holds exactly when

$$D > D_c = \bigl(\sqrt{F - G} + \sqrt{F}\bigr)^2.$$

Writing $F' = F - 1$ and $G' = G - 1$, the only kinetic requirement is $F' > G' > 0$; any $D > D_c$ gives a nonempty band, and a long enough domain then contains an unstable mode.

## Expansion

Statement prerequisites:

- [Diffusion-driven instability (Turing 1952)](../turing-patterns-and-diffusion-driven-instability/turing-instability.md)

## Sources

- T. E. Woolley, A. L. Krause and E. A. Gaffney, *Bespoke Turing systems*, Bull. Math. Biol. 83 (2021), 41. <https://doi.org/10.1007/s11538-021-00870-y> (PMCID: PMC7979634) Section 2.1: the rescaling (12)–(16), the conditions (17)–(18), the critical ratio (19) and the reading of $F' > G' > 0$. The band and the finite-domain conditions are the rescaled form of its conditions (4)–(7) for the dimensional system; it states the short- and long-domain facts only in words, and it does not write out $h$.
