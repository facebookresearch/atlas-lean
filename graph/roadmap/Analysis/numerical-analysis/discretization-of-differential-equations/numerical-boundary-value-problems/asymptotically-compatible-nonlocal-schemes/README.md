# Asymptotically compatible nonlocal schemes

Numerical discretizations of nonlocal boundary-value problems that converge to the local PDE limit along every joint refinement path $(h, \delta) \to (0, 0)$, covering Tian–Du's Galerkin theory, conforming $P_1$ FEM, moment-matching meshfree quadrature, and the 1D Fourier-symbol capstone and counterexample.

Taylor remainder bounds and Fourier identities connect to Mathlib's [`taylor_mean_remainder_bound`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Taylor.lean#L390 "taylor_mean_remainder_bound") and [`fourierIntegral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FourierTransform.lean#L81 "fourierIntegral").

- [Asymptotic compatibility of nonlocal discretizations](asymptotic-compatibility-of-nonlocal-schemes.md)
- [Tian–Du abstract Galerkin theorem for asymptotic compatibility](tian-du-abstract-ac-galerkin-theorem.md)
- [Asymptotic compatibility of conforming piecewise-linear finite elements](conforming-p1-fem-asymptotic-compatibility.md)
- [Asymptotically compatible quadrature and meshfree nonlocal schemes](quadrature-and-meshfree-ac-nonlocal-schemes.md)
- [One-dimensional uniform-grid nonlocal diffusion discretizations](nonlocal-1d-uniform-grid-p0-and-p1-discretizations.md)
- [Fourth-order Taylor local limit of one-dimensional nonlocal diffusion](nonlocal-1d-diffusion-c4-taylor-local-limit.md)
- [Exact discrete Fourier symbols for one-dimensional nonlocal P1 FEM and P0 schemes](discrete-fourier-symbol-1d-nonlocal-p1-vs-p0.md)
- [Tian–Du counterexample: wrong local limit of piecewise-constant nonlocal discretizations](tian-du-piecewise-constant-wrong-local-limit-counterexample.md)
- [Adaptive and nonlinear peridynamic asymptotic compatibility frontier](asymptotically-compatible-nonlocal-discretization-frontier.md)

## Related topics

- [Nonlocal vector calculus and peridynamics](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/nonlocal-vector-calculus-and-peridynamics/README.md)
- [Finite element method in one dimension](../../finite-element-methods/finite-element-method-in-one-dimension/README.md)
- [Céa's lemma](../../finite-element-methods/c-a-s-lemma/README.md)
