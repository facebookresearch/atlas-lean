# Yang–Yang thermodynamic Bethe ansatz for the Lieb–Liniger Bose gas

For the 1D repulsive Lieb–Liniger delta-Bose gas ($c > 0$), strict convexity of the Yang–Yang action ensures unique real Bethe roots and yields the exact ground-state and finite-temperature free energy via a nonlinear integral equation.

Consider $N$ one-dimensional bosons on a periodic ring of length $L > 0$ interacting via a repulsive contact potential of strength $c > 0$, with formal Hamiltonian

$$
H_{\mathrm{LL}} = -\sum_{j=1}^N \frac{\partial^2}{\partial x_j^2} + 2c \sum_{1 \le i < j \le N} \delta(x_i - x_j).
$$

Its Bethe ansatz equations take the logarithmic form (with distinct half-integer or integer quantum numbers $I_1 < \dots < I_N$, $I_j \in \mathbb{Z} + \frac{N-1}{2}$)

$$
L k_j + \sum_{l=1}^N 2 \arctan\!\left(\frac{k_j - k_l}{c}\right) = 2\pi I_j, \qquad j = 1, \dots, N,
$$

with energy $E = \sum_{j=1}^N k_j^2$ and momentum $P = \sum_{j=1}^N k_j$.

**Theorem (Lieb–Liniger 1963; Yang–Yang 1969).**

1. **Finite-volume root existence and uniqueness (Yang–Yang):** Because the Bethe equations are the stationarity condition $\nabla B = 0$ of the strictly convex **Yang–Yang action** $B(k_1, \dots, k_N)$, for every $c > 0$, $L > 0$, and every strictly increasing sequence $I_1 < \dots < I_N$ there exists a unique real solution $(k_1, \dots, k_N) \in \mathbb{R}^N$.
2. **Ground-state thermodynamic limit (Lieb–Liniger 1963):** In the thermodynamic limit $N, L \to \infty$ at fixed density $D = N / L > 0$, the ground-state root density $\rho(k)$ supported on $[-q, q]$ is the unique positive solution of the Fredholm integral equation of the second kind

$$
2\pi \rho(k) = 1 + \int_{-q}^q \frac{2c}{c^2 + (k - k')^2}\, \rho(k')\, dk', \qquad \int_{-q}^q \rho(k)\, dk = D,
$$

giving exact ground-state energy per unit length $e_0(D, c) = \int_{-q}^q k^2 \rho(k)\, dk$.
3. **Finite-temperature Yang–Yang equation (1969):** At temperature $T > 0$ and chemical potential $\mu \in \mathbb{R}$, the dressed excitation energy $\varepsilon(k)$ solves the nonlinear Yang–Yang integral equation

$$
\varepsilon(k) = k^2 - \mu - \frac{T}{2\pi} \int_{-\infty}^{\infty} \frac{2c}{c^2 + (k - k')^2}\, \log\!\left(1 + e^{-\varepsilon(k')/T}\right) dk',
$$

and determines the exact thermodynamic pressure

$$
P(T, \mu) = \frac{T}{2\pi} \int_{-\infty}^{\infty} \log\!\left(1 + e^{-\varepsilon(k)/T}\right) dk.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Break this frontier node into: (1) self-adjoint realization of $H_{\mathrm{LL}}$ via quadratic forms and derivative-jump boundary conditions with jump $2c\psi$ across $x_i = x_j$; (2) coordinate Bethe ansatz derivation of the Lieb–Liniger equations and proof that all roots are real for $c > 0$; (3) construction of the Yang–Yang action $B(k)$ and proof of positive definiteness of its Hessian (strict convexity and coercivity); (4) Banach contraction / Fredholm inversion for the ground-state integral equation (Lieb–Liniger 1963) and Dorlas's rigorous thermodynamic limit proof; and (5) monotone iteration existence, uniqueness, and free-energy minimization for the finite-temperature Yang–Yang equation.

## Sources

- E. H. Lieb and W. Liniger, "Exact analysis of an interacting Bose gas. I. The general solution and the ground state", *Physical Review* 130 (1963), 1605–1616. https://doi.org/10.1103/PhysRev.130.1605, §§2–4 (exact ground-state integral equation for the 1D repulsive delta-Bose gas).
- C. N. Yang and C. P. Yang, "Thermodynamics of a one-dimensional system of bosons with repulsive delta-function interaction", *Journal of Mathematical Physics* 10 (1969), 1115–1122. https://doi.org/10.1063/1.1664947, Theorems 1–3 (Yang–Yang action, root uniqueness, and finite-temperature integral equation).
- T. C. Dorlas, "Orthogonality and completeness of the Bethe ansatz eigenstates of the nonlinear Schroedinger model", *Communications in Mathematical Physics* 154 (1993), 347–376. https://doi.org/10.1007/BF02097001, Theorem 1.1 (rigorous orthogonality, completeness, and thermodynamic analysis of Lieb–Liniger Bethe eigenstates).
- V. E. Korepin, N. M. Bogoliubov and A. G. Izergin, *Quantum Inverse Scattering Method and Correlation Functions*, Cambridge Monographs on Mathematical Physics, Cambridge University Press, 1993. https://doi.org/10.1017/CBO9780511628832, Chapter I, §§3–8 (complete exposition of the Lieb–Liniger model and thermodynamic Bethe ansatz).
