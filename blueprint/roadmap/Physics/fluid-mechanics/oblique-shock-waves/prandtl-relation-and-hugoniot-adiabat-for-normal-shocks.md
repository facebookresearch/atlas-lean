# Prandtl relation and Rankine–Hugoniot adiabat across a normal shock

Across a nontrivial steady normal shock in a calorically perfect gas (`$\gamma > 1$`), the upstream and downstream speeds obey Prandtl's relation `$u_1 u_2 = a_*^2$`, and the pressure and density ratios lie on the Hugoniot adiabat with upper compression limit `$(\gamma+1)/(\gamma-1)$`.

**Theorem.** Let `$\gamma > 1$` and `$R > 0$`, and let an upstream state `$(\rho_1, u_1, p_1, T_1)$` and a distinct downstream state `$(\rho_2, u_2, p_2, T_2)$` (with `$\rho_j, p_j, T_j > 0$` and `$u_1, u_2 > 0$`) satisfy the steady normal-shock jump conditions of a calorically perfect gas. All variables are real, and the Mach numbers are `$M_j = |u_j|/\sqrt{\gamma R T_j}$`. Define the critical sonic speed `$a_* > 0$` by

$$
\frac{\gamma + 1}{2(\gamma - 1)}a_*^2 = \frac{\gamma}{\gamma - 1}\frac{p_1}{\rho_1} + \frac{1}{2}u_1^2 = \frac{\gamma}{\gamma - 1}\frac{p_2}{\rho_2} + \frac{1}{2}u_2^2.
$$

**1. Prandtl relation.** Because `$u_1 \ne u_2$`, the normal velocities satisfy

$$
u_1 u_2 = a_*^2.
$$

In particular, a physically admissible compression shock (`$M_1 > 1$`, so `$u_1 > a_*$`) necessarily decelerates the flow to a subsonic downstream state (`$u_2 < a_*$`, hence `$M_2 < 1$`).

**2. Rankine–Hugoniot adiabat and maximum density ratio.** Eliminating `$u_1$` and `$u_2$` between mass, momentum, and energy conservation yields the **Hugoniot adiabat**

$$
\frac{\rho_2}{\rho_1} = \frac{(\gamma + 1)p_2 + (\gamma - 1)p_1}{(\gamma - 1)p_2 + (\gamma + 1)p_1} = \frac{p_2/p_1 + \frac{\gamma - 1}{\gamma + 1}}{\frac{\gamma - 1}{\gamma + 1}(p_2/p_1) + 1}.
$$

The limit below is the limit of the real Hugoniot function `$H_\gamma(q) = (q + (\gamma - 1)/(\gamma + 1))/(((\gamma - 1)/(\gamma + 1))q + 1)$` as its pressure-ratio argument `$q$` tends to positive infinity, with `$\gamma$` fixed and `$\rho_2/\rho_1 = H_\gamma(p_2/p_1)$`.

Consequently, for every compression shock (`$p_2 > p_1 > 0$`), the density ratio is strictly bounded above by the strong-shock limit

$$
1 < \frac{\rho_2}{\rho_1} < \frac{\gamma + 1}{\gamma - 1}, \qquad \lim_{p_2/p_1 \to \infty} \frac{\rho_2}{\rho_1} = \frac{\gamma + 1}{\gamma - 1}
$$

(equal to `$6$` for a diatomic gas with `$\gamma = 7/5$` and `$4$` for a monatomic gas with `$\gamma = 5/3$`).

## Expansion

From $p_j/\rho_j = (\gamma+1)a_*^2/(2\gamma) - (\gamma-1)u_j^2/(2\gamma)$ and momentum balance $p_1/(\rho_1 u_1) + u_1 = p_2/(\rho_2 u_2) + u_2$ (using $\rho_1 u_1 = \rho_2 u_2$), subtracting gives $\frac{\gamma+1}{2\gamma}(u_1 - u_2)(1 - a_*^2/(u_1 u_2)) = 0$; since $u_1 \ne u_2$ and $\gamma > 1$, $u_1 u_2 = a_*^2$. For the Hugoniot adiabat, substitute $u_1^2 - u_2^2 = (p_2 - p_1)(\rho_1^{-1} + \rho_2^{-1})$ (from mass and momentum conservation) into energy balance $\frac{2\gamma}{\gamma-1}(p_2/\rho_2 - p_1/\rho_1) = u_1^2 - u_2^2$ and solve linearly for $\rho_2/\rho_1$.

Statement prerequisites:

- [Normal-shock jump conditions](../perfect-gas-ports/is-normal-shock-jump.md)
- [Classification of normal-shock branches](../perfect-gas-ports/normal-shock-classification.md)
- [Rankine–Hugoniot jump condition for hyperbolic systems of conservation laws](rankine-hugoniot-jump-condition-for-hyperbolic-systems.md)

Proof prerequisites:

- [Normal-shock jump conditions](../perfect-gas-ports/is-normal-shock-jump.md)
- [Classification of normal-shock branches](../perfect-gas-ports/normal-shock-classification.md)

## Sources

- R. Courant and K. O. Friedrichs, *Supersonic Flow and Shock Waves* (Interscience, 1948; Springer, 1976), Sections 63–67, [doi.org](https://doi.org/10.1007/978-1-4684-9364-1).
- L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987), Sections 85 and 89, pp. 322–335.
- J. D. Anderson, *Modern Compressible Flow*, 3rd ed. (McGraw-Hill, 2003), Chapter 3.
