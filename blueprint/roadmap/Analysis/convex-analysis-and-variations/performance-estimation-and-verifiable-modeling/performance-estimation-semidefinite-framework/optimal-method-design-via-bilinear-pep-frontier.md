# Optimal algorithm design via bilinear PEP minimization

Optimizing the step-size array $\mathbf{h}$ of a fixed-step first-order method to minimize the dual PEP optimal value $\inf_{\mathbf{h}} \operatorname{val}(\text{D-PEP}(\mathbf{h}))$ leads to a nonconvex bilinear matrix inequality (BMI) whose exact solutions and convex relaxations produce minimax-optimal optimization algorithms.

In the dual PEP semidefinite program (D-PEP), the constraint matrices $A_{ij}(\mathbf{h})$ and $C(\mathbf{h})$ depend affinely or quadratically on the step array $\mathbf{h}$ (linearly when $\mu = 0$ with an objective-value criterion, and quadratically when $\mu > 0$ or for distance criteria, linearized via a Schur complement). Minimizing $\tau$ jointly over $(\mathbf{h}, \lambda, \tau)$ therefore couples the algorithm parameters $\mathbf{h}$ and the dual multipliers $\lambda$ bilinearly. For special structures, such as Kim and Fessler's relaxation of Drori–Teboulle's dual PEP leading to OGM, or recursive constructions yielding silver step schedules, analytical change-of-variables or branch-and-bound reductions render the design problem tractable and yield provably optimal methods.

## Expansion

To break this frontier node into self-contained leaves, expand into:

- Schur-complement reformulation of the dual PEP constraint $S(\lambda, \tau, \mathbf{h}) \succeq 0$ isolating the bilinear coupling between $\lambda$ and $\mathbf{h}$.
- The Drori–Teboulle and Kim–Fessler convex relaxation that fixes a sparse multiplier pattern $\lambda$ to convert step-size design into a linear SDP in $\mathbf{h}$, recovering the Optimized Gradient Method.
- Branch-and-bound and spatial-relaxation certificates for global optimality of nonconvex BMI-PEP problems.
- Extension of PEP design to non-fixed-step adaptive schedules (line search, Polyak step size, and silver step schedules).

## Depends on

- [Dual Performance Estimation semidefinite program](dual-pep-semidefinite-program.md)
- [Strong SDP duality and completeness of sum-of-squares PEP certificates](strong-sdp-duality-and-completeness-of-sos-certificates.md)
- [Potential-function and Lyapunov PEP formulation](lyapunov-and-potential-function-pep-formulation.md)

## Proof depends on

- [Dual Performance Estimation semidefinite program](dual-pep-semidefinite-program.md)
- [Strong SDP duality and completeness of sum-of-squares PEP certificates](strong-sdp-duality-and-completeness-of-sos-certificates.md)

## Sources

- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 4, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- D. Kim and J. A. Fessler, "Optimized first-order methods for smooth convex minimization," *Mathematical Programming* 159(1–2):81–107, 2016, Section 4, [doi:10.1007/s10107-015-0949-3](https://doi.org/10.1007/s10107-015-0949-3).
- A. B. Taylor, J. M. Hendrickx, and F. Glineur, "Smooth strongly convex interpolation and exact worst-case performance of first-order methods," *Mathematical Programming* 161(1–2):307–345, 2017, Section 4.3, [doi:10.1007/s10107-016-1009-3](https://doi.org/10.1007/s10107-016-1009-3).
