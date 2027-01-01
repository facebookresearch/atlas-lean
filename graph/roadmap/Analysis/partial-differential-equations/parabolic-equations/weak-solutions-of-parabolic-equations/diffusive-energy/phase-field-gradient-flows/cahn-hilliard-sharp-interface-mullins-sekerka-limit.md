# Sharp-interface Mullins–Sekerka limit of the Cahn–Hilliard equation

As $\varepsilon \to 0^+$, solutions $(u^\varepsilon, \mu^\varepsilon)$ of the rescaled Cahn–Hilliard equation converge on the smooth existence interval of the Hele–Shaw / Mullins–Sekerka free-boundary problem to $\pm 1$ separated by an evolving interface $\Gamma_t$ obeying the Gibbs–Thomson law and normal-flux jump law.

Let $d \in \{2, 3\}$, let $\Omega \subset \mathbb{R}^d$ be a bounded smooth open domain, and consider the rescaled Cahn–Hilliard system on $\Omega \times (0, T]$ with homogeneous Neumann boundary conditions $\partial_\nu u^\varepsilon = \partial_\nu \mu^\varepsilon = 0$ on $\partial\Omega$:

$$
u^\varepsilon_t = \Delta \mu^\varepsilon, \qquad \mu^\varepsilon = -\varepsilon \Delta u^\varepsilon + \frac{1}{\varepsilon} F'(u^\varepsilon), \qquad F(u) = \frac{1}{4}(u^2 - 1)^2.
$$

Suppose that on $[0, T]$ the Mullins–Sekerka free-boundary problem admits a smooth evolving family of closed embedded hypersurfaces $\Gamma_t \subset\subset \Omega$ dividing $\Omega$ into an interior region $\Omega_t^+$ and an exterior region $\Omega_t^- = \Omega \setminus \overline{\Omega_t^+}$, together with a harmonic potential $\mu^0(\cdot, t)$ on $\Omega \setminus \Gamma_t$ satisfying:

- $\Delta \mu^0 = 0$ in $\Omega \setminus \Gamma_t$ and $\partial_\nu \mu^0 = 0$ on $\partial\Omega$;
- **Gibbs–Thomson law on $\Gamma_t$:** $\mu^0 = \frac{c_0}{2} \kappa$ on $\Gamma_t$, where $c_0 = \frac{2\sqrt{2}}{3}$, $\nu_{\Gamma_t}$ is the unit normal pointing out of $\Omega_t^+$ into $\Omega_t^-$, and $\kappa$ is the sum of principal curvatures of $\Gamma_t$ with the sign convention $\kappa > 0$ when $\Omega_t^+$ is convex;
- **Normal-velocity jump law on $\Gamma_t$:** $V = \frac{1}{2} [\partial_{\nu_{\Gamma_t}} \mu^0]_{\Gamma_t}$, where $V$ is the normal velocity of $\Gamma_t$ in direction $\nu_{\Gamma_t}$ and the jump $[\partial_{\nu_{\Gamma_t}} \mu^0]_{\Gamma_t}$ is taken from $\Omega_t^+$ across $\Gamma_t$ into $\Omega_t^-$ (exterior minus interior normal derivative).

Then for every sufficiently well-prepared family of initial data $u^\varepsilon(\cdot, 0)$ (matched to $\Gamma_0$ to high order in $\varepsilon$), as $\varepsilon \to 0^+$:

$$
u^\varepsilon \to +1 \quad \text{locally uniformly in } \bigcup_{t \in [0, T]} (\Omega_t^+ \times \{t\}), \qquad u^\varepsilon \to -1 \quad \text{locally uniformly in } \bigcup_{t \in [0, T]} (\Omega_t^- \times \{t\}),
$$

and $\mu^\varepsilon \to \mu^0$ uniformly on $\overline{\Omega} \times [0, T]$ (Alikakos–Bates–Chen 1994). Globally in time (past topological changes), subsequences converge to varifold solutions of the Mullins–Sekerka problem (Chen 1996).

## Depends on

- [Energy dissipation, mass conservation, and well-posedness of Allen–Cahn and Cahn–Hilliard equations](allen-cahn-and-cahn-hilliard-energy-dissipation.md)
- [Modica–Mortola sharp-interface Gamma-convergence](modica-mortola-sharp-interface-gamma-convergence.md)

## Proof depends on

- [Energy dissipation, mass conservation, and well-posedness of Allen–Cahn and Cahn–Hilliard equations](allen-cahn-and-cahn-hilliard-energy-dissipation.md)
- [Modica–Mortola sharp-interface Gamma-convergence](modica-mortola-sharp-interface-gamma-convergence.md)
- [First-order inner equations and the Mullins–Sekerka interface laws](first-order-inner-equations-and-the-mullins-sekerka-laws.md), for the first step of the matched asymptotic expansion
- [Linearization of the double-well equation at the optimal profile](linearization-at-the-optimal-profile.md), for the spectral bound of the linearized operator across the interface
- [Subsequential compactness of the Cahn–Hilliard phase](cahn-hilliard-phase-compactness.md)
- [Diffuse stress identity for the Cahn–Hilliard chemical potential](cahn-hilliard-diffuse-stress-identity.md)
- [Uniform elliptic bound for the Cahn–Hilliard chemical potential](cahn-hilliard-chemical-potential-bound.md)

## Expansion

The first-order inner equations, which give the two interface laws, and the one-dimensional spectral gap at the optimal profile have pages of their own. What remains is to add pages, each with its source, for:

- the matched asymptotic expansion to higher order (Pego 1989; Alikakos–Bates–Chen 1994), which gives the approximate solutions and the well-prepared initial data;
- the spectral lower bound for the linearized Cahn–Hilliard operator along a diffuse interface (Chen 1994);
- the error estimate for the approximate solution on $[0, T]$ (Alikakos–Bates–Chen 1994);
- the global-in-time varifold convergence (Chen 1996, Theorem 2.1). Phase compactness, the diffuse stress identity and the elliptic bound for the chemical potential are linked above. The remaining steps are to extract the weak limits of the chemical potential and of the diffuse measures, to control the positive part of the discrepancy (gradient energy density minus potential energy density), and to define and construct the limiting varifold solution. For that solution, verify the weak transport equation, the first-variation identity and the limiting dissipation inequality without imposing multiplicity one.

## Sources

- [N. D. Alikakos, P. W. Bates and X. Chen, *Convergence of the Cahn–Hilliard equation to the Hele–Shaw model*, Arch. Ration. Mech. Anal. 128(2) (1994), 165–205](https://doi.org/10.1007/bf00375025), Theorem 2.1.
- [X. Chen, *Global asymptotic limit of solutions of the Cahn–Hilliard equation*, J. Differential Geom. 44(2) (1996), 262–311](https://doi.org/10.4310/jdg/1214458973), Theorem 1.1, and Section 2.3, Theorem 2.1, p. 271, with its proof in Section 3.5, pp. 282–284.
- [R. L. Pego, *Front migration in the nonlinear Cahn–Hilliard equation*, Proc. R. Soc. Lond. A 422(1863) (1989), 261–278](https://doi.org/10.1098/rspa.1989.0027), Section 3.
