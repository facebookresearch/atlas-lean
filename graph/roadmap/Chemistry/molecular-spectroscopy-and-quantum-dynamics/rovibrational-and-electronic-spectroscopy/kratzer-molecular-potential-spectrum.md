# Kratzer Molecular Potential Exact Spectrum

The Kratzer potential, a Coulomb attraction plus an inverse-square repulsion with minimum at the bond length, has an exactly solvable radial problem whose bound states form an infinite Rydberg-like series accumulating at zero.

Let $m, D_e, r_e > 0$ and let $l \in \{0, 1, 2, \dots\}$. Consider the Kratzer potential

$$
V(r) = -2D_e\left(\frac{r_e}{r} - \frac{r_e^2}{2r^2}\right), \qquad r > 0,
$$

which has its minimum $V(r_e) = -D_e$. Set $\gamma^2 = 2mD_er_e^2/\hbar^2$ and $s = -\tfrac12 + \sqrt{(l + \tfrac12)^2 + \gamma^2}$, so $s(s+1) = l(l+1) + \gamma^2$. Let $H_l = -\frac{\hbar^2}{2m}\frac{d^2}{dr^2} + \frac{\hbar^2 l(l+1)}{2mr^2} + V(r)$ on $L^2(0,\infty)$, taken as the Friedrichs extension (the unique self-adjoint realization when $s \ge \tfrac12$). Then the essential spectrum of $H_l$ is $[0, \infty)$, and its negative eigenvalues are exactly

$$
E_{v l} = -\frac{D_e\gamma^2}{(v + s + 1)^2}, \qquad v = 0, 1, 2, \dots,
$$

each simple, with radial eigenfunctions

$$
u_{v l}(r) \propto \rho^{s+1} e^{-\rho/2} L_v^{(2s+1)}(\rho), \qquad \rho = \frac{2\gamma^2 r}{r_e (v + s + 1)} .
$$

## Context

Kratzer's potential was one of the first molecular models with both a correct equilibrium bond length and exact rotation-vibration levels. Its solvability via the hydrogen-like radial equation makes it a benchmark for rotating-vibrator models.

## Depends on

None.

## Proof depends on

None.

## Expansion

The inverse-square term of $V$ combines with the centrifugal term into $\frac{\hbar^2 s(s+1)}{2mr^2}$, so $H_l$ is the hydrogen-like radial operator with effective angular momentum $s$ and Coulomb coupling $2D_er_e$. With $\kappa = \sqrt{-2mE}/\hbar$ and $u = \rho^{s+1}e^{-\rho/2}w(\rho)$, $\rho = 2\kappa r$, the equation becomes Kummer's equation; normalizability at infinity forces termination, $w = L_v^{(2s+1)}$, and $\gamma^2/(\kappa r_e) = v + s + 1$, giving the energies. The Friedrichs extension selects the behavior $r^{s+1}$ at the origin, and when $s \ge \tfrac12$ the operator is limit point at $0$. Prerequisites: Kummer functions and Laguerre polynomials, Weyl limit-point/limit-circle theory for inverse-square potentials, Friedrichs extensions, and the essential spectrum of Coulomb-type radial operators.

## Sources

- A. Kratzer, Die ultraroten Rotationsspektren der Halogenwasserstoffe, Z. Phys. 3, 289-307 (1920), [doi:10.1007/BF01327754](https://doi.org/10.1007/BF01327754)
- S. Flugge, Practical Quantum Mechanics, Springer (1971), Problem 69, [doi:10.1007/978-3-642-61995-3](https://doi.org/10.1007/978-3-642-61995-3)
