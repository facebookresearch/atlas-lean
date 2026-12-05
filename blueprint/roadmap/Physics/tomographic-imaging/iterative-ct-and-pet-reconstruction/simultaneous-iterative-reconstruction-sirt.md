# Weighted simultaneous iterative reconstruction technique (SIRT)

The simultaneous iterative reconstruction technique (SIRT) updates all image pixels simultaneously using weighted backprojection of all ray residuals, generalizing Landweber iteration to diagonal row- and column-weighted tomographic systems.

**Definition.** Let $A \in \mathbb{R}^{m \times n}$ ($m, n \ge 1$) be a system matrix with positive diagonal row-weighting matrix $R = \operatorname{diag}(r_1, \dots, r_m)$ ($r_i > 0$) and positive diagonal column-weighting matrix $C = \operatorname{diag}(c_1, \dots, c_n)$ ($c_j > 0$), let $y \in \mathbb{R}^m$, and let $\omega > 0$ be a step size. Starting from $x^{(0)} \in \mathbb{R}^n$, the **weighted SIRT iteration** is

$$x^{(k+1)} = x^{(k)} + \omega\,C A^\mathsf{T} R\bigl(y - A x^{(k)}\bigr), \qquad k \ge 0.$$

Standard tomographic parameterizations for nonnegative $A$ with positive row and column sums are:

- *Landweber iteration*: $R = I_m$, $C = I_n$ (the finite-dimensional case of [Landweber iteration](../../../Analysis/operator-theory/compact-and-fredholm/regularization-of-ill-posed-linear-equations/landweber-iteration-with-the-discrepancy-principle.md));
- *Cimmino's method*: $r_i = (m \|a_i\|_2^2)^{-1}$ and $c_j = 1$;
- *Simultaneous Algebraic Reconstruction Technique (SART)*: $r_i = (\sum_{j=1}^n A_{ij})^{-1}$ and $c_j = (\sum_{i=1}^m A_{ij})^{-1}$.

## Remarks

With respect to the weighted inner products $\langle u, v \rangle_{C^{-1}} = u^\mathsf{T} C^{-1} v$ and $\langle p, q \rangle_R = p^\mathsf{T} R q$, $C A^\mathsf{T} R$ is the adjoint of $A$, casting SIRT as preconditioned gradient descent on the weighted residual objective $\frac{1}{2}\|Ax - y\|_R^2$.

## Depends on

- [Finite CT design linearity](../finite-ct-design-agreement/ct-design-apply.md)
- [Landweber iteration stopped by the discrepancy principle](../../../Analysis/operator-theory/compact-and-fredholm/regularization-of-ill-posed-linear-equations/landweber-iteration-with-the-discrepancy-principle.md)

## Proof depends on

None.

## Sources

- J. Gregor and T. Benson, "Computational analysis and improvement of SIRT", *IEEE Transactions on Medical Imaging* 27(7) (2008), 918–924, Section II (unified $C A^\mathsf{T} R$ SIRT framework), <https://doi.org/10.1109/TMI.2008.923696>.
- G. T. Herman, *Fundamentals of Computerized Tomography: Image Reconstruction from Projections*, 2nd ed., Springer (2009), Chapter 12 (simultaneous iterative methods), <https://doi.org/10.1007/978-1-84628-723-7>.
