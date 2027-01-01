# Macroscopic kinetic limits and opinion fragmentation

How the large-population limit of bounded-confidence opinion dynamics clusters is open: the sources give partial results for particular continuum models, and none of them can predict the number of limiting clusters in general.

## Statement

Take the bounded-confidence kernel $\phi_\varepsilon(r) = \mathbf{1}_{r \le \varepsilon}$ (or a smooth compactly supported approximation) on $\mathbb{R}^d$.

1. (**Discrete-time Eulerian model.**) Canuto, Fagnani and Tilli study the Eulerian map $x(t+1) = x(t) + \tau u(t)$ acting on probability measures, with the interaction normalised by the total number of agents; they note that Krause's normalisation by the number of neighbours does not fit their framework and leave the continuous-time model aside. They show that the limit is a convex combination of Dirac masses pairwise at least the confidence radius apart, and they have no tool to predict the number of masses.
2. (**Noisy McKean–Vlasov equation.**) For the total-mass-normalised drift with additive noise of amplitude $\sigma > 0$ on a periodic domain,

    $$
    \partial_t \mu_t + \nabla \cdot \bigl(w_{\mu_t}\, \mu_t\bigr) = \frac{\sigma^2}{2} \Delta \mu_t, \qquad w_{\mu}(x) = \int \phi_\varepsilon(\|y - x\|_2)(y - x)\, d\mu(y),
    $$

    Garnier, Papanicolaou and Yang give linear-stability estimates around the uniform state and state that in general it is not known how to determine the number of clusters; Chayes and Panferov show that the transition from the uniform state is generically discontinuous.
3. (**Open direction.**) The continuous-time, degree-normalised equation

    $$
    \partial_t \mu_t + \nabla \cdot \bigl(v_{\mu_t}\, \mu_t\bigr) = \frac{\sigma^2}{2} \Delta \mu_t, \qquad v_{\mu}(x) = \frac{\int \phi_\varepsilon(\|y - x\|_2)(y - x)\, d\mu(y)}{\int \phi_\varepsilon(\|y - x\|_2)\, d\mu(y)},
    $$

    the formal continuum limit of Hegselmann–Krause dynamics: whether empirical measures converge to its solutions, and how its stationary states split into consensus, polarization and fragmentation.

## Expansion

This frontier umbrella result splits into the following modular measure-theoretic and PDE components:

- **Well-posedness of the Eulerian bounded-confidence equation:** establish existence, stability, and $L^p$ / Wasserstein contraction estimates for smooth kernels and for the discontinuous cutoff $\mathbf{1}_{r \le \varepsilon}$ (Canuto–Fagnani–Tilli 2012).
- **Large-time clustering of measure-valued solutions:** lift finite-agent convex-hull contraction and truncated quadratic energy dissipation to probability measures on $\mathbb{R}^d$, proving weak convergence to finite atomic combinations separated by $\ge \varepsilon$.
- **Fokker–Planck bifurcation and noise-induced transitions:** analyze the Fourier spectrum of the linearized nonlocal Fokker–Planck operator around the uniform state on $\mathbb{T}^1$ to characterize the critical diffusion threshold $\sigma_c(\varepsilon)$ separating disordered uniform equilibria from polarized/clustered steady states.
- **Co-evolving adaptive networks:** separate the fixed-radius metric kernel from topological adaptive-rewiring opinion models where network disconnection and opinion polarization co-evolve.
- [Single-cluster limit for rotationally symmetric Eulerian opinions](rotational-symmetry-in-eulerian-bounded-confidence.md): with a Euclidean cutoff, a time step $0<\tau<1$, and rotationally invariant planar initial data of finite second moment, the discrete-time Eulerian model converges to one cluster at the center of symmetry. This does not determine the cluster count for initial data without that symmetry.

## Depends on

- [Finite-time convergence and clustering in Hegselmann–Krause dynamics](hegselmann-krause-finite-time-convergence-and-clustering.md)
- [Quadratic energy dissipation in Hegselmann–Krause dynamics](hegselmann-krause-energy-lyapunov-monotonicity.md)

## Proof depends on

- [Finite-time convergence and clustering in Hegselmann–Krause dynamics](hegselmann-krause-finite-time-convergence-and-clustering.md)
- [Quadratic energy dissipation in Hegselmann–Krause dynamics](hegselmann-krause-energy-lyapunov-monotonicity.md)
- [Single-cluster limit for rotationally symmetric Eulerian opinions](rotational-symmetry-in-eulerian-bounded-confidence.md)

## Sources

- C. Canuto, F. Fagnani, and P. Tilli, ["An Eulerian approach to the analysis of Krause's consensus models"](https://doi.org/10.1137/110822065), *SIAM Journal on Control and Optimization* 50 (2012), no. 1, 243–265, Theorems 3.3 and 4.6.
- B. Düring, P. Markowich, J.-F. Pietschmann, and M.-T. Wolfram, ["Boltzmann and Fokker–Planck equations modelling opinion formation in the presence of strong leaders"](https://doi.org/10.1098/rspa.2009.0239), *Proceedings of the Royal Society A* 465 (2009), 3687–3708.
- J. Garnier, G. Papanicolaou, and T.-W. Yang, ["Consensus convergence with stochastic effects"](https://doi.org/10.1007/s10013-016-0190-2), *Vietnam Journal of Mathematics* 45 (2017), no. 1–2, 51–75.
- L. Chayes and V. Panferov, ["The McKean–Vlasov equation in finite volume"](https://doi.org/10.1007/s10955-009-9913-z), *Journal of Statistical Physics* 138 (2010), no. 1–3, 351–380.
- A. V. Proskurnikov and R. Tempo, ["A tutorial on modeling and analysis of dynamic social networks. Part II"](https://doi.org/10.1016/j.arcontrol.2018.03.005), *Annual Reviews in Control* 45 (2018), 166–190.
