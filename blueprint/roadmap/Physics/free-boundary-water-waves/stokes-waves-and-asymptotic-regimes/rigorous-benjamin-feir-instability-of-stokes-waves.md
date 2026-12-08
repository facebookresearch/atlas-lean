# Rigorous spectral Benjamin–Feir instability of Stokes waves

Linearizing the full two-dimensional gravity water-wave equations around a small-amplitude periodic Stokes wave yields Floquet–Bloch eigenvalues with strictly positive real part whenever $kh > k_c h \approx 1.363$ or in infinite depth.

**Theorem (Bridges–Mielke; Nguyen–Strauss).** Let $g > 0$, $k > 0$, and either finite depth $h > 0$ with $kh > k_c h \approx 1.36278$ (Bridges–Mielke 1995, who construct the finite-depth small-amplitude Stokes branch via spatial center-manifold reduction) or infinite depth $h = +\infty$ (Nguyen–Strauss 2023, along the Levi-Civita Stokes branch). Let $(\eta_\varepsilon, \psi_\varepsilon, c_\varepsilon)$ be the small-amplitude branch of $2\pi/k$-periodic Stokes waves and let $\mathcal{L}_\varepsilon(\mu)$ denote the Floquet–Bloch linearized water-wave operator in the co-moving frame with Floquet exponent $\mu \in (-k/2, k/2)$.

Then there exists $\varepsilon_1 > 0$ such that for every $0 < |\varepsilon| < \varepsilon_1$, there exists a nonempty open interval of Floquet exponents $\mu$ near $0$ (scaling as $0 < |\mu| < C|\varepsilon|$) for which $\mathcal{L}_\varepsilon(\mu)$ possesses a complex eigenvalue $\lambda(\mu, \varepsilon)$ with strictly positive real part

$$
\operatorname{Re} \lambda(\mu, \varepsilon) > 0.
$$

In particular, small-amplitude Stokes waves are spectrally unstable in the full nonlinear gravity water-wave problem.

## Depends on

- [Benjamin–Feir modulational instability threshold for finite-depth Stokes waves](benjamin-feir-modulational-instability-threshold.md)
- [Shape derivative and Taylor expansion of the Dirichlet–Neumann operator](../hamiltonian-and-well-posedness/dirichlet-neumann-shape-derivative-and-taylor-expansion.md)

## Proof depends on

- [Benjamin–Feir modulational instability threshold for finite-depth Stokes waves](benjamin-feir-modulational-instability-threshold.md)
- [Shape derivative and Taylor expansion of the Dirichlet–Neumann operator](../hamiltonian-and-well-posedness/dirichlet-neumann-shape-derivative-and-taylor-expansion.md)

## Expansion

A complete expansion breaks the rigorous spectral proof into: (1) linearization of the Zakharov–Craig–Sulem or conformal water-wave equations around $(\eta_\varepsilon, \psi_\varepsilon)$ and Floquet–Bloch decomposition; (2) characterization of the four-dimensional generalized kernel at $(\mu, \varepsilon) = (0, 0)$ arising from phase, mass, potential, and wave-speed symmetries; (3) Kato / Lyapunov–Schmidt finite-dimensional spectral reduction to a $4 \times 4$ Hamiltonian matrix $B(\mu, \varepsilon)$; and (4) third-order asymptotic expansion of the reduced eigenvalues verifying splitting off the imaginary axis into $\operatorname{Re} \lambda > 0$.

## Sources

- T. J. Bridges and A. Mielke, *A proof of the Benjamin–Feir instability*, Arch. Ration. Mech. Anal. 133(2) (1995), 145–198, Theorem 1.1, [DOI:10.1007/bf00376815](https://doi.org/10.1007/bf00376815).
- H. Q. Nguyen and W. A. Strauss, *Proof of modulational instability of Stokes waves in deep water*, Commun. Pure Appl. Math. 76(5) (2023), 1035–1084, Theorem 1.1, [DOI:10.1002/cpa.22073](https://doi.org/10.1002/cpa.22073).
