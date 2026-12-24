# Acceleration and multiplier at a regular configuration

Let $g:\mathbb R^n\to\mathbb R^m$ be $C^2$. Fix $q,v\in\mathbb R^n$ with $G=Dg(q)$ of rank $m$. Let $M\in\mathbb R^{n\times n}$ be the symmetric positive definite mass matrix at $q$ and let $f\in\mathbb R^n$ be the force at the given position, velocity and time, independent of the multiplier. There is exactly one pair $(a,\lambda)\in\mathbb R^n\times\mathbb R^m$ satisfying the force balance and the acceleration constraint:

$$
Ma=f+G^{\mathsf T}\lambda,\qquad Ga+D^2g(q)[v,v]=0.
$$

The matrix $H=GM^{-1}G^{\mathsf T}$ is symmetric positive definite and invertible. The multiplier is the unique solution of

$$
H\lambda+GM^{-1}f+D^2g(q)[v,v]=0.
$$

## Depends on

- [Position, velocity and acceleration constraints](holonomic-constraint-levels.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)

## Proof depends on

- [The inverse of a positive definite matrix is positive definite](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md)
- [Congruence by a full-row-rank matrix preserves positive definiteness](../../../../Probability/linear-models-multivariate/ordinary-least-squares/restricted-residual-maximum-likelihood-error-con/pos-def-mul-mul-transpose.md)
- [Nonsingularity of the saddle-point block matrix](../../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/det-from-blocks-zero-transpose-ne-zero-o.md)

## Sources

- L. R. Petzold and F. A. Potra, [*ODAE methods for the numerical solution of Euler-Lagrange equations*](https://cse.cs.ucsb.edu/sites/cse.cs.ucsb.edu/files/publications/ANM101992.pdf), Applied Numerical Mathematics 10 (1992), §2, pp. 399–400, (2.1a), (2.3), (2.5)–(2.7); §3, p. 401, (3.4c), (3.5a)–(3.5b) and the following paragraph, and pp. 404–405, proof of Lemma 3.2, (3.26) and the paragraph after (3.30). Here $g$ has no explicit time dependence and $\lambda$ is the negative of their multiplier.
- M. Arnold, [*DAE aspects of multibody system dynamics*](https://www2.mathematik.uni-halle.de/reports/sources/2016/01-2016.pdf), in *Surveys in Differential-Algebraic Equations IV*, Springer, 2017. Numbering follows the author's Halle Report 01 (2016), §2.2, pp. 9–11, (14), (17) and Lemma 1, and p. 13, Remark 3(b) on nonsingularity of $GM^{-1}G^{\mathsf T}$. The multiplier has the opposite sign here.
