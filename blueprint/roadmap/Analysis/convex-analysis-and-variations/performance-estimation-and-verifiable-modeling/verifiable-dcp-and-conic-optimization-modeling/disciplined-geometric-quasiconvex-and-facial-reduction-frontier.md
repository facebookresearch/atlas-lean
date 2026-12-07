# Frontier extensions: DGP, DQCP, non-symmetric cones, and facial reduction certificates

Extending verifiable optimization modeling beyond standard symmetric-cone DCP encompasses Disciplined Geometric Programming (DGP), Disciplined Quasiconvex Programming (DQCP), non-symmetric exponential and power cones, and Borwein–Wolkowicz–Pataki facial reduction certificates that restore strong duality and short infeasibility certificates for ill-posed SDPs.

Standard DCP requires convexity under ordinary addition and relies on Slater's condition for dual attainment. Log-log convex programs (DGP), quasiconvex programs solved via bisection over convex sublevel sets (DQCP), entropy/relative-entropy models over the non-symmetric exponential cone, and degenerate SDPs lacking strictly feasible points (such as weakly infeasible instances) require richer canonicalization transformations and multi-step algebraic certificate hierarchies.

## Expansion

To break this frontier node into self-contained leaves, expand into:

- Disciplined Geometric Programming (DGP): log-log convexity/concavity rules and exact exponential change-of-variables equivalence to DCP.
- Disciplined Quasiconvex Programming (DQCP): quasiconvex/quasiconcave composition rules and bisection-over-sublevel-set conic feasibility reductions.
- Non-symmetric exponential cone $\mathcal{K}_{\exp} = \overline{\{(x, y, z) : y > 0,\, y e^{x/y} \le z\}}$ and three-dimensional power cones: dual-cone characterization and primal-dual optimality certificates.
- Borwein–Wolkowicz–Pataki facial reduction and Liu–Pataki short certificates of weak infeasibility and zero-gap extended duals for degenerate SDPs (resolving the $2 \times 2$ and $3 \times 3$ SDP pathologies).
- Rational/exact-arithmetic certificate rounding for floating-point interior-point SDP solutions (connecting to verifiable PEP and IQC LMI certification).

## Depends on

- [Lifting conic optimality and infeasibility certificates back to DCP problems](canonicalization-certificate-lifting-between-dcp-and-conic-form.md)
- [Weak infeasibility and nonzero duality gaps in semidefinite programming](weak-infeasibility-and-duality-gap-pathology-in-sdp.md)
- [Homogeneous self-dual embedding for conic optimality and infeasibility certificates](homogeneous-self-dual-embedding-for-conic-programs.md)

## Proof depends on

- [Exactness of recursive conic canonicalization for DCP problems](soundness-of-epigraph-canonicalization-for-monotone-compositions.md)
- [Weak infeasibility and nonzero duality gaps in semidefinite programming](weak-infeasibility-and-duality-gap-pathology-in-sdp.md)

## Sources

- G. Pataki, "Strong duality in conic linear programming: facial reduction and extended duals," in *Computational and Analytical Mathematics*, Springer, 2013, [doi:10.1007/978-1-4614-7621-4_28](https://doi.org/10.1007/978-1-4614-7621-4_28).
- M. Liu and G. Pataki, "Exact duals and short certificates of infeasibility and weak infeasibility in conic linear programming," *Mathematical Programming* 167(2):435–480, 2018, [doi:10.1007/s10107-017-1136-5](https://doi.org/10.1007/s10107-017-1136-5).
- A. Agrawal, R. Verschueren, S. Diamond, and S. Boyd, "A rewriting system for convex optimization problems," *Journal of Control and Decision* 5(1):42–60, 2018, [doi:10.1080/23307706.2017.1397554](https://doi.org/10.1080/23307706.2017.1397554).
