# Multidimensional affine scheduling and parametric Ehrhart iteration counting

Every static-control affine loop nest with bounded iteration domains admits a valid multidimensional affine schedule computed via iterative Farkas linear programs, and the number of integer iterations in any parametric rational polytope is given by a piecewise Ehrhart quasipolynomial across convex parameter chambers.

In the [polyhedral loop model](affine-loop-nests-and-iteration-domains.md):

**1. Multidimensional scheduling (Feautrier, 1992).** Any static-control affine loop nest with bounded iteration domains admits a finite-dimensional lexicographic affine schedule $\Theta_S = (\theta_S^{(1)}, \dots, \theta_S^{(k)})$ into $\mathbb{Z}^k$ satisfying

$$
\Theta_S(\vec{i}, \vec{p}) \prec_{\mathrm{lex}} \Theta_T(\vec{j}, \vec{p})
$$

on every dependence polyhedron, constructed greedily by repeatedly maximizing the set of strongly satisfied dependences via [Farkas linear constraints](affine-schedules-and-farkas-legality-characterization.md).

**2. Parametric Ehrhart counting (Clauss and Loechner, 1998).** For a parametric rational polytope $\mathcal{D}(p) = \{i \in \mathbb{Z}^d : A i + B p + c \ge 0\}$, the parameter space partitions into finitely many convex *chambers* on each of which $|\mathcal{D}(p)|$ is an Ehrhart quasipolynomial in $p$ of degree at most $d$, enabling exact compile-time footprint and memory-traffic counting.

## Expansion

This frontier umbrella node collects multidimensional polyhedral scheduling and parametric iteration counting and decomposes into the following atomic prerequisites:

- **Lexicographic multidimensional schedule validity:** define $k$-dimensional schedules and Feautrier's incremental satisfaction algorithm (Feautrier, Part II, 1992), proving termination in bounded dimension.
- **Pluto communication-minimizing tiling objective:** formulate Bondhugula et al.'s affine objective bounding reuse distance $\theta_T(\vec{j}) - \theta_S(\vec{i}) \le \vec{u} \cdot \vec{p} + w$ to synthesize maximally permutable tilable bands.
- **Chamber decomposition and Ehrhart quasipolynomials:** state Ehrhart's theorem for rational polytope dilates and Clauss–Loechner chamber decompositions for parametric polytopes.

## Depends on

- [Affine loop nests and polyhedral iteration domains](affine-loop-nests-and-iteration-domains.md)
- [Legal affine schedules and Feautrier's Farkas characterization](affine-schedules-and-farkas-legality-characterization.md)
- [Loop tiling legality for fully permutable loop bands](loop-tiling-legality-for-fully-permutable-bands.md)

## Proof depends on

- [Legal affine schedules and Feautrier's Farkas characterization](affine-schedules-and-farkas-legality-characterization.md)
- [Loop tiling legality for fully permutable loop bands](loop-tiling-legality-for-fully-permutable-bands.md)

## Sources

- P. Feautrier, "Some Efficient Solutions to the Affine Scheduling Problem. Part II. Multidimensional Time", *International Journal of Parallel Programming* 21(6):389–420, 1992, [doi:10.1007/BF01379404](https://doi.org/10.1007/BF01379404), Sections 2–4.
- P. Clauss and V. Loechner, "Parametric Analysis of Polyhedral Iteration Spaces", *Journal of VLSI Signal Processing Systems* 19(2):179–194, 1998, [doi:10.1023/A:1008069920230](https://doi.org/10.1023/A:1008069920230), Section 3.
- U. Bondhugula, A. Hartono, J. Ramanujam and P. Sadayappan, "A Practical Automatic Polyhedral Parallelizer and Locality Optimizer", *Proceedings of ACM SIGPLAN PLDI '08*, 2008, pp. 101–113, [doi:10.1145/1375581.1375595](https://doi.org/10.1145/1375581.1375595), Section 3.
