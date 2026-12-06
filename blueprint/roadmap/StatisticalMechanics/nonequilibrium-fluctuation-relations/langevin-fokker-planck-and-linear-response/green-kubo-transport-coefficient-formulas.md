# Green–Kubo formulas for linear transport coefficients

Under integrable decay of equilibrium current autocorrelations, the Green–Kubo formulas express linear transport coefficients $L_{ij}$ (diffusivity, mobility, viscosity, conductivity) as time integrals $\beta \int_0^\infty \langle J_i(t) J_j(0) \rangle_{\mathrm{eq}}\,dt$.

Consider a classical equilibrium system at inverse temperature $\beta > 0$ driven weakly by constant thermodynamic forces $F = (F_1, \dots, F_m) \in \mathbb{R}^m$ conjugate to centered microscopic fluxes (currents) $J = (J_1, \dots, J_m)$ with $J_i = \mathcal{L}_0 A_i$ (or microscopic phase-space currents $J_i = \dot{A}_i$, $\langle J_i \rangle_{\mathrm{eq}} = 0$). Assume the equilibrium current cross-correlation functions are absolutely integrable on $[0, \infty)$:

$$
\int_0^{\infty} \big|\langle J_i(t)\, J_j(0) \rangle_{\mathrm{eq}}\big|\, dt < \infty
\qquad \text{for all } 1 \le i, j \le m.
$$

**Theorem (Green, 1954; Kubo, 1957).**

1. (General Green–Kubo matrix.) The linear-response transport matrix $L_{ij} = \lim_{t\to\infty} \partial_{F_j} \langle J_i(t)\rangle|_{0}$ relating the asymptotic linear-response currents $\sum_j L_{ij} F_j$ to small constant driving forces switched on at $t = 0$ is given by

$$
L_{ij} = \beta \int_0^{\infty} \langle J_i(t)\, J_j(0) \rangle_{\mathrm{eq}}\, dt
\qquad (1 \le i, j \le m).
$$

2. (Self-diffusion / Einstein–Kubo formula.) For a tagged particle with stationary velocity process $v(t) \in \mathbb{R}^d$ having zero mean and componentwise integrable autocorrelations $\int_0^\infty |\langle v_a(t) v_b(0)\rangle|\, dt < \infty$ for all $1 \le a, b \le d$, the symmetric effective diffusion tensor satisfies

$$
D_{ab} = \lim_{t \to \infty} \frac{1}{2t}\, \langle (X_a(t) - X_a(0))(X_b(t) - X_b(0)) \rangle_{\mathrm{eq}} = \frac{1}{2} \int_0^{\infty} \Big(\langle v_a(t)\, v_b(0) \rangle_{\mathrm{eq}} + \langle v_b(t)\, v_a(0) \rangle_{\mathrm{eq}}\Big)\, dt
$$

(which reduces to $\int_0^\infty \langle v_a(t) v_b(0) \rangle_{\mathrm{eq}}\, dt$ when time-reversal symmetry holds with even velocity-product parity).

In particular, the symmetric part $\frac{1}{2}(L + L^\top)$ is positive semidefinite by Bochner's theorem, ensuring nonnegative entropy production $\dot{S} = \sum_{i,j} F_i L_{ij} F_j \ge 0$ in the linear-response regime.

## Depends on

- [Kubo linear response formula and fluctuation–dissipation theorem](kubo-linear-response-and-fluctuation-dissipation-theorem.md): Kubo linear response formula for perturbed equilibrium expectations

## Proof depends on

- [Kubo linear response formula and fluctuation–dissipation theorem](kubo-linear-response-and-fluctuation-dissipation-theorem.md): time integration of the causal response function $R_{J_i A_j}(t) = \beta \langle J_i(t) J_j(0) \rangle_{\mathrm{eq}}$

## Sources

- M. S. Green, "Markoff random processes and the statistical mechanics of time-dependent phenomena. II. Irreversible processes in fluids", *Journal of Chemical Physics* 22 (1954), 398–413, [doi:10.1063/1.1740082](https://doi.org/10.1063/1.1740082).
- R. Kubo, "Statistical-mechanical theory of irreversible processes. I", *Journal of the Physical Society of Japan* 12 (1957), 570–586, §4, [doi:10.1143/JPSJ.12.570](https://doi.org/10.1143/JPSJ.12.570).
- G. A. Pavliotis, *Stochastic Processes and Applications*, Springer, 2014, §4.7 and §6.2, [doi:10.1007/978-1-4939-1323-7](https://doi.org/10.1007/978-1-4939-1323-7).
