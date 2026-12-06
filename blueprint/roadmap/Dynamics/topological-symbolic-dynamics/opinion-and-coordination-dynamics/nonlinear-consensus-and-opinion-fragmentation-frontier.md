# Macroscopic kinetic limits and opinion fragmentation

As the population size $n \to \infty$, the empirical measure of bounded-confidence opinion dynamics converges in Wasserstein distance to weak measure-valued solutions of a nonlinear nonlocal continuity (or Fokker–Planck) equation, whose stationary states exhibit sharp transitions between global consensus, polarization, and multi-cluster fragmentation.

## Statement

Consider the $n$-agent continuous-time bounded-confidence particle system with pairwise drift $\phi_\varepsilon(\|x_j - x_i\|_2)(x_j - x_i) / n$ (or its degree-normalized Hegselmann–Krause counterpart) on $\mathbb{R}^d$ with kernel $\phi_\varepsilon(r) = \mathbf{1}_{r \le \varepsilon}$ (or a smooth compactly supported approximation) and optional additive Brownian noise of amplitude $\sigma \ge 0$:

$$
\partial_t \mu_t + \nabla \cdot \bigl(v_{\mu_t}\, \mu_t\bigr) = \frac{\sigma^2}{2} \Delta \mu_t, \qquad v_{\mu}(x) = \frac{\int_{\mathbb{R}^d} \phi_\varepsilon(\|y - x\|_2)(y - x)\, d\mu(y)}{\int_{\mathbb{R}^d} \phi_\varepsilon(\|y - x\|_2)\, d\mu(y)}.
$$

1. (**Deterministic Eulerian / Wasserstein limit, $\sigma = 0$.**) For smooth bounded-confidence kernels $\phi_\varepsilon$, empirical measures $\mu_t^{(n)} = \frac{1}{n}\sum_{i=1}^n \delta_{x_i(t)}$ converge in the $1$-Wasserstein metric to the unique measure-valued solution $\mu_t$ of the nonlocal continuity equation, and for the sharp cutoff $\phi_\varepsilon(r) = \mathbf{1}_{r \le \varepsilon}$ Canuto, Fagnani, and Tilli construct measure-valued Eulerian solutions that converge weakly as $t \to \infty$ to finite sums of Dirac masses pairwise separated by at least $\varepsilon$.
2. (**Order–disorder and clustering bifurcation, $\sigma > 0$.**) For the noisy bounded-confidence Fokker–Planck equation on a periodic domain, linear stability analysis around the uniform density identifies a critical noise-to-interaction threshold below which the uniform state loses stability and bifurcates into clustered stationary profiles (Garnier, Papanicolaou, and Yang; Chayes and Panferov).

## Expansion

This frontier umbrella result splits into the following modular measure-theoretic and PDE components:

- **Well-posedness of the Eulerian bounded-confidence equation:** establish existence, stability, and $L^p$ / Wasserstein contraction estimates for smooth kernels and for the discontinuous cutoff $\mathbf{1}_{r \le \varepsilon}$ (Canuto–Fagnani–Tilli 2012).
- **Large-time clustering of measure-valued solutions:** lift finite-agent convex-hull contraction and truncated quadratic energy dissipation to probability measures on $\mathbb{R}^d$, proving weak convergence to finite atomic combinations separated by $\ge \varepsilon$.
- **Fokker–Planck bifurcation and noise-induced transitions:** analyze the Fourier spectrum of the linearized nonlocal Fokker–Planck operator around the uniform state on $\mathbb{T}^1$ to characterize the critical diffusion threshold $\sigma_c(\varepsilon)$ separating disordered uniform equilibria from polarized/clustered steady states.
- **Co-evolving adaptive networks:** separate the fixed-radius metric kernel from topological adaptive-rewiring opinion models where network disconnection and opinion polarization co-evolve.

## Depends on

- [Finite-time convergence and clustering in Hegselmann–Krause dynamics](hegselmann-krause-finite-time-convergence-and-clustering.md)
- [Quadratic energy dissipation in Hegselmann–Krause dynamics](hegselmann-krause-energy-lyapunov-monotonicity.md)

## Proof depends on

- [Finite-time convergence and clustering in Hegselmann–Krause dynamics](hegselmann-krause-finite-time-convergence-and-clustering.md)
- [Quadratic energy dissipation in Hegselmann–Krause dynamics](hegselmann-krause-energy-lyapunov-monotonicity.md)

## Sources

- C. Canuto, F. Fagnani, and P. Tilli, ["An Eulerian approach to the analysis of Krause's consensus models"](https://doi.org/10.1137/110822065), *SIAM Journal on Control and Optimization* 50 (2012), no. 1, 243–265, Theorems 3.3 and 4.6.
- B. Düring, P. Markowich, J.-F. Pietschmann, and M.-T. Wolfram, ["Boltzmann and Fokker–Planck equations modelling opinion formation in the presence of strong leaders"](https://doi.org/10.1098/rspa.2009.0239), *Proceedings of the Royal Society A* 465 (2009), 3687–3708.
- J. Garnier, G. Papanicolaou, and T.-W. Yang, ["Consensus convergence with stochastic effects"](https://doi.org/10.1007/s10013-016-0190-2), *Vietnam Journal of Mathematics* 45 (2017), no. 1–2, 51–75.
- L. Chayes and V. Panferov, ["The McKean–Vlasov equation in finite volume"](https://doi.org/10.1007/s10955-009-9913-z), *Journal of Statistical Physics* 138 (2010), no. 1–3, 351–380.
- A. V. Proskurnikov and R. Tempo, ["A tutorial on modeling and analysis of dynamic social networks. Part II"](https://doi.org/10.1016/j.arcontrol.2018.03.005), *Annual Reviews in Control* 45 (2018), 166–190.
