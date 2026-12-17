# Multigrid methods

Multigrid solves the linear systems of discretized elliptic problems in a number of operations proportional to the number of unknowns. Classical iterations such as weighted Jacobi damp the oscillatory components of the error quickly but the smooth ones very slowly; a smooth error is well represented on a coarser grid, where a correction is computed and interpolated back. On the one-dimensional model problem the eigenvalues of weighted Jacobi show the smoothing (damping factor at most $1/3$ on the upper half of the spectrum for the weight $2/3$), and the Galerkin coarse-grid operator built from linear interpolation and full weighting is again the second-difference matrix on the coarse grid, which is what makes the recursion to a hierarchy of grids possible.

- [Weighted Jacobi smoothing for the one-dimensional model problem](weighted-jacobi-smoothing-for-the-one-dimensional-model-problem.md)
- [Two-grid iteration](two-grid-iteration.md)
- [Galerkin coarse-grid operator for the one-dimensional model problem](galerkin-coarse-grid-operator-for-the-one-dimensional-model-problem.md)
- [Preconditioning and multigrid V-cycle contraction](preconditioning-and-v-cycle-contraction/README.md)

## Related topics

- [Stationary iterative methods](../stationary-iterative-methods/README.md): Jacobi, Gauss–Seidel and SOR as smoothers.
- [Numerical methods for boundary value problems](../../finite-difference-and-finite-volume-methods/numerical-boundary-value-problems/README.md): the discrete Laplacians whose systems multigrid solves.

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 3, Section 3, "Multigrid methods". <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- G. Strang, *Computational Science and Engineering*, draft sections for MIT OpenCourseWare 18.086, spring 2006, Section 6.2, "Iterative Methods", and Section 6.3, "Multigrid Methods". <https://ocw.mit.edu/courses/18-086-mathematical-methods-for-engineers-ii-spring-2006/resources/am62/>, <https://ocw.mit.edu/courses/18-086-mathematical-methods-for-engineers-ii-spring-2006/resources/am63/>
- B. Seibold, *18.336 Numerical Methods for Partial Differential Equations*, MIT OpenCourseWare, spring 2009, lecture 11, "Efficient methods for sparse linear systems: Multigrid". <https://ocw.mit.edu/courses/18-336-numerical-methods-for-partial-differential-equations-spring-2009/resources/mit18_336s09_lec11/>

- [Base mul Vec v Cycle](base-mul-vec-v-cycle.md)

- [Correction mul Vec prolongation](correction-mul-vec-prolongation.md)

- [Inverse sub step eq mul Vec](inverse-sub-step-eq-mul-vec.md)

- [Sub step eq mul Vec](sub-step-eq-mul-vec.md)

- [Dirichlet Matrix1 D](dirichlet-matrix1-d.md)

- [Dirichlet Stencil1 D](dirichlet-stencil1-d.md)
