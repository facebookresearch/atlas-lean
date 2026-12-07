# Frontier IQC and dissipativity certificates for nonconvex and adaptive dynamics

Extending Lur'e IQC and automated Lyapunov LMI synthesis beyond fixed-step convex optimization—to Polyak–Łojasiewicz and weakly convex landscapes, distributed/decentralized optimization, nonlinear adaptive step-size controllers, and higher-order polynomial SOS Lyapunov functions—constitutes a research frontier linking control theory and verifiable optimization.

In nonconvex smooth optimization, gradients no longer satisfy global sector or Zames–Falb monotonicity IQCs; instead, local quadratic constraints (such as the Polyak–Łojasiewicz inequality, quadratic growth, or $\mathcal{F}_{-L, L}$ nonconvex interpolation) yield non-monotonic or state-dependent storage inequalities. Likewise, adaptive algorithms (AdaGrad, Adam, Barzilai–Borwein) introduce state-dependent step gains whose Lur'e interconnections are nonlinear or parameter-varying rather than LTI.

## Expansion

To break this frontier node into self-contained leaves, expand into:

- Quadratic-constraint LMI certification of linear convergence under the Polyak–Łojasiewicz (PL) and error-bound inequalities without global convexity (linking to the existing PL gradient descent page).
- Continuous-time dissipativity and KYP-style Lyapunov synthesis for accelerated ODE flows (linking to the existing Bregman–Lagrangian and Su–Boyd–Candès pages) and exact discretization error budgets.
- Linear parameter-varying (LPV) and gain-scheduled IQC LMIs for adaptive step-size methods and distributed consensus-gradient algorithms over graphs.
- Higher-degree sum-of-squares (SOS) polynomial Lyapunov functions for nonlinear operator-splitting and saddle-point dynamics where quadratic storage functions are conservative.

## Depends on

- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)
- [Time-varying dissipation LMI for sublinear convergence rates](time-varying-lyapunov-lmi-for-sublinear-rates.md)
- [Equivalence of automated Lyapunov SDP verification and one-step PEP](automated-lyapunov-sdp-via-pep-and-iqc-equivalence.md)
- [Smooth nonconvex interpolation conditions](../function-and-operator-interpolation/smooth-nonconvex-interpolation-conditions.md)

## Proof depends on

- [Dissipation LMI certifying linear convergence via hard IQCs](iqc-dissipation-inequality-lmi-for-exponential-convergence.md)
- [Time-varying dissipation LMI for sublinear convergence rates](time-varying-lyapunov-lmi-for-sublinear-rates.md)

## Sources

- L. Lessard, B. Recht, and A. Packard, "Analysis and design of optimization algorithms via integral quadratic constraints," *SIAM Journal on Optimization* 26(1):57–95, 2016, Section 6, [doi:10.1137/15M1009597](https://doi.org/10.1137/15M1009597).
- M. Fazlyab, A. Ribeiro, M. Morari, and V. M. Preciado, "Analysis of optimization algorithms via integral quadratic constraints: nonstrongly convex problems," *SIAM Journal on Optimization* 28(3):2654–2689, 2018, Section 5, [doi:10.1137/17M1136845](https://doi.org/10.1137/17M1136845).
- A. Taylor, B. Van Scoy, and L. Lessard, "Lyapunov functions for first-order methods: tight automated convergence guarantees," *Proceedings of the 35th International Conference on Machine Learning (ICML 2018)*, PMLR 80:4897–4906, 2018, [PMLR v80](https://proceedings.mlr.press/v80/taylor18a.html).
