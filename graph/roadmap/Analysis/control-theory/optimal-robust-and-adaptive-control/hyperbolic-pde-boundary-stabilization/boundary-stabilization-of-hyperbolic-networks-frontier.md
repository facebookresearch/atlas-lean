# Boundary stabilization of 1D nonlinear hyperbolic balance laws on networks

Stabilizing 1D quasilinear hyperbolic balance laws on star-shaped and cyclic networks (such as irrigation canal networks, multi-link freeway networks, and coupled PDE–ODE moving-vehicle controls) requires network-level weighted Lyapunov functions, return-method or backstepping designs, and global large-data estimates beyond small $H^2$ perturbations.

Consider a finite network of $N$ intervals $[0, L_k]$ carrying $2 \times 2$ or $n \times n$ quasilinear hyperbolic balance laws (such as Saint-Venant canals or ARZ freeway links) coupled at internal nodes by physical conservation and compatibility conditions and actuated at external boundary nodes or moving Lagrangian agents. Extending local single-reach stabilization to general networks presents three core frontier objectives:

1. (**Network dissipative Lyapunov conditions.**) Constructing edge-dependent weight matrices $P_k(x)$ such that internal node couplings and external feedbacks jointly yield exponential $H^2$ and $C^1$ stability on tree, star-shaped, and cyclic graphs (Bastin–Coron 2016, Ch. 7–8; Hayat 2021).
2. (**Large-data and shock-tolerant stabilization.**) Extending classical $C^1$/$H^2$ stabilization beyond the small-data shock-free regime to BV weak entropy solutions and moving-actuator PDE–ODE traffic systems (Coron–Wang 2013; Hayat 2021).
3. (**Nonlocal and backstepping network controllers.**) Synthesizing output-feedback and Volterra-backstepping controllers across coupled heterodirectional links with delays and unknown disturbances.

## Depends on

- [Exponential boundary feedback stabilization of the 1D Saint-Venant equations](saint-venant-boundary-feedback-stabilization.md)
- [Boundary backstepping stabilization of congested ARZ freeway traffic](arz-freeway-boundary-stabilization-by-backstepping.md)
- [Stabilization of ring-road stop-and-go traffic waves by a single Lagrangian autonomous vehicle](lagrangian-av-stabilization-of-ring-road-stop-and-go-waves.md)
- [Local exact boundary controllability of 1D quasilinear hyperbolic systems](exact-boundary-controllability-1d-quasilinear-hyperbolic.md)

## Proof depends on


- [Exponential boundary feedback stabilization of the 1D Saint-Venant equations](saint-venant-boundary-feedback-stabilization.md)
- [Boundary backstepping stabilization of congested ARZ freeway traffic](arz-freeway-boundary-stabilization-by-backstepping.md)
- [Stabilization of ring-road stop-and-go traffic waves by a single Lagrangian autonomous vehicle](lagrangian-av-stabilization-of-ring-road-stop-and-go-waves.md)
- [Local exact boundary controllability of 1D quasilinear hyperbolic systems](exact-boundary-controllability-1d-quasilinear-hyperbolic.md)
- [L¹ monotonicity under zero-reference nonlocal flux feedback](nonlocal-feedback-l1-monotonicity.md)

## Expansion

The scalar nonlocal-velocity model and its zero-reference $L^1$ monotonicity estimate supply the setup and control of the $L^1$ part of the BV norm for classical solutions. The remaining steps are:

1. Explicit block-matrix boundary dissipativity conditions for cascaded and star-shaped $2\times2$ hyperbolic networks, including Saint-Venant pools and gas or traffic networks.
2. Boundary stabilization in the BV norm for scalar conservation laws with nonlocal or delayed velocity feedback, including total-variation decay for the nonlocal closed loop and analysis of the delayed case.
3. Coupled PDE–ODE backstepping and Lyapunov stabilization of continuum ARZ traffic by a moving autonomous vehicle.
4. Observability and output-feedback separation principles for hyperbolic networks.

## Sources

- [G. Bastin and J.-M. Coron, *Stability and Boundary Stabilization of 1-D Hyperbolic Systems*, Birkhäuser, 2016](https://doi.org/10.1007/978-3-319-32062-5), Chapters 7–8.
- [A. Hayat, Boundary stabilization of 1D hyperbolic systems, *Annu. Rev. Control* 52 (2021), 222–242](https://doi.org/10.1016/j.arcontrol.2021.10.009), Sections 5–6.
- [J.-M. Coron and Z. Wang, Output feedback stabilization for a scalar conservation law with a nonlocal velocity, *SIAM J. Math. Anal.* 45 (2013), 2646–2665](https://doi.org/10.1137/120902203), Theorem 1.1.
