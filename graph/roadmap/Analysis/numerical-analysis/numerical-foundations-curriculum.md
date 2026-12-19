# Numerical foundations: a reading path through numerical methods and numerical linear algebra

This guide organizes the graph's numerical analysis and numerical linear algebra into a course sequence, from an undergraduate first course in numerical methods to a graduate course in numerical linear algebra. It covers conditioning, floating-point error and stability; nonlinear equations; interpolation and approximation; numerical differentiation and quadrature; direct and iterative solution of linear systems; least squares; the singular value decomposition and eigenvalue problems; and sparse, preconditioned, Krylov and randomized linear algebra. Time integration of differential equations, discretizations of partial differential equations, stochastic simulation, inverse problems, uncertainty quantification and high-performance workflows build on this material and are outside this guide.

The scope follows two course pages and three textbooks, all openly available: MIT's undergraduate *Introduction to Numerical Analysis* (18.330), whose topics run from series expansions, numerical differentiation and integration, interpolation and splines, and root finding to Fourier and spectral methods and least squares; MIT's graduate *Introduction to Numerical Methods* (18.335J), a numerical linear algebra course on floating point and stability, the SVD, least squares and QR, LU and Cholesky factorization, stationary iterations, eigenvalue algorithms, Krylov methods, preconditioning, Newton and quasi-Newton methods, and randomized linear algebra; T. A. Driscoll and R. J. Braun's *Fundamentals of Numerical Computation*; and Y. Saad's books on sparse linear systems and large eigenvalue problems. Each module below lists what a student should be able to do after it, the statements in the graph that carry it, and a computational project. Statements are linked once, in the module that first needs them.

## Prerequisites

Single-variable calculus with the [mean value theorem](../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), [Rolle's theorem](../real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md), [Taylor's theorem with the Lagrange remainder](../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md) and the [intermediate value theorem](../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md); a first course in [linear algebra](../../LinearAlgebra/README.md), including eigenvalues, the [spectral theorem for normal matrices](../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/README.md) and [positive definite matrices](../../LinearAlgebra/positive-definite-matrices/README.md); and some programming. The graduate half also uses norms and inner products at the level of a first course in analysis, and basic probability for the randomized methods.

## Undergraduate core

### 1. Floating point, conditioning and stability

Outcomes: model rounding as $\mathrm{fl}(a \circ b) = (a \circ b)(1 + \delta)$ with $|\delta| \le u$; distinguish the conditioning of a problem from the stability of an algorithm; bound the forward error of a backward stable algorithm by the condition number times the backward error; recognize cancellation and choose summation orders and compensated sums.

- [Floating-point rounding](../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/floating-point-rounding/README.md) and [Rounding error analysis](../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/README.md), with [Forward error bounded by condition times backward error](../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/forward-error-bounded-by-condition-times-backward-error.md) and [Perturbation bound for the sum returned by Kahan summation](../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/kahan-compensated-summation/returned-sum-perturbation-bound.md).
- [Perturbation theory for linear systems](../../LinearAlgebra/matrix-decompositions/perturbation-theory-for-linear-systems/README.md): the condition number bound and the backward error of an approximate solution.
- [Horner's method](../../ComputerScience/algebraic-and-numerical-algorithms/horner-s-method/README.md) and [interval arithmetic](interval-arithmetic-and-certified-computation/interval-arithmetic/README.md) as two ways of evaluating with controlled error.

Project: compute $\sum 1/k^2$ forwards, backwards, pairwise and with compensated summation in single and double precision, and compare the observed errors with the a priori bounds.

### 2. Nonlinear equations

Outcomes: bracket a root and bound the bisection error; analyze fixed-point iteration by the contraction mapping argument and by $|g'(p)|$; prove local quadratic convergence of Newton's method and recognize when it fails; know that the secant method converges superlinearly with order $(1 + \sqrt5)/2$ without derivatives; relate the sensitivity of a simple root $r$ to $1/|f'(r)|$.

- [Bisection method](nonlinear-equations-and-optimisation-methods/bisection-method/README.md).
- [Fixed-point iteration](nonlinear-equations-and-optimisation-methods/fixed-point-iteration/README.md): [local convergence of fixed-point iteration](nonlinear-equations-and-optimisation-methods/fixed-point-iteration/local-convergence-of-fixed-point-iteration.md).
- [Newton's method](nonlinear-equations-and-optimisation-methods/newton-s-method/README.md), with its [local quadratic convergence](nonlinear-equations-and-optimisation-methods/newton-s-method/newton-method-local-quadratic-convergenc.md) and [global convergence for increasing convex functions](nonlinear-equations-and-optimisation-methods/newton-s-method/global-convergence-of-newton-s-method-for-increasing-convex-functions.md); in one dimension the secant equation of [quasi-Newton methods](nonlinear-equations-and-optimisation-methods/quasi-newton-methods/README.md) gives the secant method.

Project: compare bisection, fixed-point iteration, Newton and secant on $\cos x = x$ and on a polynomial with a double root, estimating the convergence order from the errors.

### 3. Interpolation and approximation

Outcomes: construct interpolating polynomials in Newton and barycentric form; state and use the interpolation error formula; explain the Runge phenomenon through Lebesgue constants and avoid it with Chebyshev points; build natural cubic splines and state their minimal curvature property; characterize best uniform approximations by equioscillation.

- [Polynomial and spline interpolation](quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/README.md), with the [interpolation error at Chebyshev points](quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/interpolation-error-at-chebyshev-points.md) and the [exponential growth of Lebesgue constants of equispaced points](quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/barycentric-interpolation/lebesgue-constants-of-equispaced-points-grow-exponentially.md).
- [Lagrange interpolation](../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/README.md) and [Chebyshev series and interpolation](../approximation-theory/chebyshev-series-and-interpolation/README.md).
- [Minimax property of the Chebyshev polynomials](../approximation-theory/minimax-property-of-the-chebyshev-polynomials/README.md), the [Chebyshev equioscillation theorem](../approximation-theory/chebyshev-equioscillation-theorem/README.md) and [best approximation in normed spaces](../approximation-theory/best-approximation-in-normed-spaces/README.md).

Project: interpolate $1/(1 + 25x^2)$ at equispaced and Chebyshev points with the barycentric formula, plot the error against the degree, and compare with a natural cubic spline on the same nodes.

### 4. Numerical differentiation and quadrature

Outcomes: derive finite-difference formulas and their truncation errors; balance truncation against rounding when choosing a step; improve a formula by Richardson extrapolation; derive the midpoint, trapezoidal and Simpson rules and their composite errors; construct Gaussian quadrature from orthogonal polynomials; explain why the trapezoidal rule is exceptionally accurate for periodic analytic integrands.

- [Numerical differentiation](quadrature-interpolation-and-differentiation/numerical-differentiation/README.md), with [Richardson extrapolation of the centered difference](quadrature-interpolation-and-differentiation/numerical-differentiation/richardson-extrapolation-of-the-centered-difference.md).
- [Numerical quadrature](quadrature-interpolation-and-differentiation/numerical-quadrature/README.md): midpoint, trapezoidal, Simpson and Gaussian rules, including the [composite trapezoidal rule](quadrature-interpolation-and-differentiation/numerical-quadrature/trapezoidal-integral.md) and its [geometric convergence for periodic analytic functions](quadrature-interpolation-and-differentiation/numerical-quadrature/geometric-convergence-of-the-trapezoidal-rule-for-periodic-analytic-functions.md); the [Euler–Maclaurin formula](../asymptotic-analysis/euler-maclaurin-formula-and-bernoulli-kernels/euler-maclaurin-formula.md) explains the nonperiodic case.

Project: plot the error of a centered difference against $h$ on a log scale to locate the optimal step; integrate $e^{\cos x}$ over a period and $e^x$ over $[0, 1]$ with the trapezoidal, Simpson and Gauss rules and compare the observed orders.

### 5. Direct methods for linear systems

Outcomes: perform Gaussian elimination as an LU factorization and count its operations; explain why partial pivoting is used and what element growth means for stability; factor symmetric positive definite matrices by Cholesky without pivoting; exploit banded structure.

- [Gaussian elimination and reduced row echelon form](../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/README.md) and [LU decomposition](../../LinearAlgebra/matrix-decompositions/lu-decomposition/README.md).
- [Growth in Gaussian elimination with partial pivoting](../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/growth-in-gaussian-elimination-with-partial-pivoting.md) and the backward stability results of rounding error analysis.
- [Cholesky factorization](../../LinearAlgebra/matrix-decompositions/cholesky-factorization/README.md): [existence and uniqueness](../../LinearAlgebra/matrix-decompositions/cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md).

Project: implement LU with and without partial pivoting and Cholesky; measure residuals and errors on random, Hilbert and tridiagonal matrices, and observe the $n^3$ cost.

### 6. Least squares, QR and the SVD

Outcomes: set up linear least-squares problems and the normal equations; explain why the normal equations square the condition number; solve least-squares problems stably by Householder QR; compute and interpret the SVD, the pseudoinverse and low-rank approximations.

- [Linear least squares](../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/linear-least-squares/README.md) and the [condition number of the normal equations](../../LinearAlgebra/matrix-decompositions/perturbation-theory-for-linear-systems/condition-number-of-the-normal-equations.md).
- [QR factorization](../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/README.md), including [QR by Householder reflections](../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/qr-factorization-by-householder-reflections.md).
- [Singular value decomposition](../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/README.md), [singular values](../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/README.md) and the [pseudoinverse](../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/README.md).

Project: fit polynomials of increasing degree to noisy data by the normal equations, by QR and by the SVD, and compare the accuracy as the Vandermonde matrix becomes ill-conditioned.

### 7. Eigenvalues: first algorithms

Outcomes: locate eigenvalues with Gerschgorin discs; run power iteration and inverse iteration with a shift and predict their linear rates; certify a computed eigenpair of a Hermitian matrix from its residual.

- [Eigenvalue error bounds](numerical-linear-algebra/eigenvalue-error-bounds/README.md): the [Gerschgorin circle theorem](numerical-linear-algebra/eigenvalue-error-bounds/gerschgorin-circle-theorem.md), the [convergence of the power method](numerical-linear-algebra/eigenvalue-error-bounds/convergence-of-the-power-method.md), the [convergence of inverse iteration](numerical-linear-algebra/eigenvalue-error-bounds/convergence-of-inverse-iteration.md) and residual bounds such as the [Kato–Temple inequality](numerical-linear-algebra/eigenvalue-error-bounds/kato-temple-inequality.md).
- [Power iteration and the Rayleigh quotient](../../LinearAlgebra/eigenvalues-and-canonical-forms/power-iteration-and-the-rayleigh-quotient/README.md) for symmetric matrices, and the [Schur decomposition](../../LinearAlgebra/matrix-decompositions/schur-decomposition/README.md).

Project: find the largest and the smallest eigenvalues of a discrete Laplacian by power and inverse iteration, and compare the observed rates with the eigenvalue ratios.

### 8. Stationary iterative methods

Outcomes: write Jacobi, Gauss–Seidel and SOR as splittings; prove convergence from the spectral radius and from diagonal dominance; choose the SOR parameter for consistently ordered matrices.

- [Stationary iterative methods](numerical-linear-algebra/stationary-iterative-methods/README.md) and the [convergence of the Jacobi method](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/jacobi-method/README.md).

Project: solve the five-point Poisson system by Jacobi, Gauss–Seidel and optimal SOR and compare iteration counts as the grid is refined.

## Graduate core

### 9. Matrix perturbation theory and the SVD

Outcomes: prove the min–max characterizations and Weyl's inequalities; bound eigenvalue perturbations of normal and diagonalizable matrices; bound the rotation of eigenvectors and invariant subspaces under a perturbation by the eigengap; state the Eckart–Young theorem and the polar decomposition.

- [Eigenvalue inequalities and perturbation](../operator-theory/eigenvalue-inequalities/README.md): the [Courant–Fischer min–max theorem](../operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/README.md), [Weyl's eigenvalue inequalities](../operator-theory/eigenvalue-inequalities/weyl-s-eigenvalue-inequalities/README.md), the [Bauer–Fike theorem](../operator-theory/eigenvalue-inequalities/bauer-fike-theorem/README.md) and the [Eckart–Young theorem](../operator-theory/eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md).
- The [Davis–Kahan sin θ theorem](numerical-linear-algebra/eigenvalue-error-bounds/davis-kahan-sin-theta-theorem.md) for eigenvectors, and the [polar decomposition](../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/polar-decomposition/README.md).

Project: perturb a symmetric matrix with a small eigengap by random noise and compare the observed angle between eigenvectors with the sin θ bound.

### 10. Eigenvalue algorithms for large and dense problems

Outcomes: reduce to Hessenberg or tridiagonal form; explain the QR algorithm as simultaneous iteration and the role of shifts; build Krylov bases by the Arnoldi and Lanczos processes and use Ritz values; accelerate with shift-and-invert.

- [Arnoldi and Lanczos iterations](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/README.md) and the subspace iteration and deflation results under [eigenvalue error bounds](numerical-linear-algebra/eigenvalue-error-bounds/README.md).

Project: compute the extreme eigenvalues of a large sparse symmetric matrix by Lanczos and watch the Ritz values converge, with and without reorthogonalization.

### 11. Krylov methods for linear systems

Outcomes: derive conjugate gradients as energy-norm minimization over Krylov spaces and GMRES and MINRES as residual minimization; prove the polynomial bounds and the $\sqrt\kappa$ rate; explain the effect of nonnormality on GMRES.

- [Conjugate gradient method](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/README.md), [GMRES](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/README.md) and [projection methods for linear systems](numerical-linear-algebra/stationary-iterative-methods/projection-methods-for-linear-systems/README.md).
- Their convergence: the [GMRES bound for diagonalizable matrices](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/gmres-residual-bound-for-diagonalizable-matrices.md) and the [convergence of MINRES for positive definite matrices](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/minres-residual-bound-for-positive-definite-matrices.md).

Project: solve a two-dimensional Poisson problem and a convection–diffusion problem with CG, MINRES and restarted GMRES, and compare the residual histories with the bounds.

### 12. Preconditioning and sparse matrices

Outcomes: transform a symmetric positive definite system by a symmetric positive definite preconditioner without losing symmetry; predict the effect of a preconditioner from the spectrum of $M^{-1}A$; use Jacobi, SSOR and incomplete Cholesky preconditioners; explain fill-in in sparse elimination and why ordering matters.

- [Convergence of preconditioned conjugate gradients](../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/convergence-of-preconditioned-conjugate-gradients.md).
- The NP-completeness of [minimum fill-in](../../TheoryOfComputation/np-completeness/graph-covering-and-domination/minimum-fill-in/README.md), which is why sparse direct solvers order heuristically.
- [Communication lower bounds](../../ComputerScience/algebraic-and-numerical-algorithms/communication-lower-bounds/README.md) and [matrix multiplication algorithms](../../ComputerScience/algebraic-and-numerical-algorithms/matrix-multiplication-algorithms/README.md), for the cost model behind blocked and sparse kernels.

Project: precondition CG for a variable-coefficient diffusion matrix by Jacobi and by incomplete Cholesky; plot the spectra of $M^{-1}A$ and the iteration counts against the grid size.

### 13. Randomized numerical linear algebra

Outcomes: approximate the range of a matrix by random sampling and bound the expected error by the tail singular values; estimate traces from matrix–vector products and compute their variances; solve consistent overdetermined systems by randomized row projections; use random embeddings that preserve norms.

- [Randomized range finder](../../LinearAlgebra/matrix-decompositions/randomized-range-finder/README.md).
- [Randomized numerical linear algebra](../../LinearAlgebra/matrix-decompositions/randomized-numerical-linear-algebra/README.md): the [randomized Kaczmarz method](../../LinearAlgebra/matrix-decompositions/randomized-numerical-linear-algebra/randomized-kaczmarz-converges-in-expectation.md) and the [Rademacher trace estimator](../../LinearAlgebra/matrix-decompositions/randomized-numerical-linear-algebra/girard-hutchinson-trace-estimators.md), with [Hutchinson's randomized trace estimator](../../Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit/hutchinson-randomized-trace-estimator.md).
- The [Johnson–Lindenstrauss lemma](../../Geometry/metric-geometry/metric-embeddings/johnson-lindenstrauss.md) and [matrix concentration inequalities](../../Probability/concentration-inequalities/matrix-concentration-inequalities/README.md).

Project: compute a rank-$k$ approximation of an image or a kernel matrix by the randomized range finder with and without power iterations, and compare with the truncated SVD; estimate the trace of a matrix function with the Hutchinson estimator and check the predicted variance.

## Graduate electives

- **Approximation theory**: [approximation theory](../approximation-theory/README.md), including [Bernstein polynomials](../approximation-theory/bernstein-approximation/bernstein-polynomials/README.md), [sparse recovery under the restricted isometry property](../approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/README.md) and [low-rank matrix recovery](../approximation-theory/low-rank-matrix-recovery/README.md).
- **Fast transforms and algorithms**: the [fast Fourier transform](../../ComputerScience/algebraic-and-numerical-algorithms/fast-fourier-transform/README.md) and [Strassen's algorithm](../../ComputerScience/algebraic-and-numerical-algorithms/strassen-algorithm/README.md).
- **Mixed precision**: [iterative refinement in mixed precision](../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/rounding-error-analysis/mixed-precision-iterative-refinement-convergence-contract.md).
- **Smooth optimization**: [line search methods](nonlinear-equations-and-optimisation-methods/line-search-methods/README.md), [quasi-Newton methods](nonlinear-equations-and-optimisation-methods/quasi-newton-methods/README.md) and [Newton's method for minimization](../convex-analysis-and-variations/optimization-algorithms/newton-s-method-for-minimization/README.md).
- **Statistics and data**: [principal component analysis](../../Probability/linear-models-multivariate/principal-component-analysis/README.md), where the SVD and the Davis–Kahan theorem meet sampling.

## Sources

- MIT 18.330, *Introduction to Numerical Analysis*, Spring 2012 (L. Demanet), MIT OpenCourseWare: syllabus (prerequisites and topics) and lecture notes (series and sequences; integrals as sums and derivatives as differences; interpolation; nonlinear equations; spectral interpolation, differentiation and quadrature). <https://ocw.mit.edu/courses/18-330-introduction-to-numerical-analysis-spring-2012/pages/syllabus/>
- MIT 18.335J/6.7310J, *Introduction to Numerical Methods*, Fall 2025: syllabus (topics and prerequisites) and lecture summaries 1–24. <https://github.com/mitmath/18335/blob/b04d12e294ea84895413e7d096eb7c72ea8b912d/README.md>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition: Chapters 1–5 and 7–9 (floating point and conditioning; linear systems; overdetermined systems; roots of nonlinear equations; piecewise interpolation, finite differences and integration; matrix analysis; Krylov methods; global function approximation). <https://fncbook.com/>
- R. Barrett et al., *Templates for the Solution of Linear Systems: Building Blocks for Iterative Methods*, second edition, SIAM, 1994, Chapters 2–3 (stationary and nonstationary iterative methods, preconditioners). <https://www.netlib.org/templates/templates.pdf>
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003, Chapters 4–6 and 9. <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
- Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011, Chapters 3–4 and 6. <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
- D. Levy, *Introduction to Numerical Analysis*, lecture notes, University of Maryland, version of 4 January 2021, Chapters 2–6, including Section 2.5, the secant method and its order of convergence. <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
- P.-G. Martinsson and J. A. Tropp, Randomized numerical linear algebra: foundations and algorithms, *Acta Numerica* 29 (2020), 403–572; arXiv:2002.01387. <https://arxiv.org/abs/2002.01387>
