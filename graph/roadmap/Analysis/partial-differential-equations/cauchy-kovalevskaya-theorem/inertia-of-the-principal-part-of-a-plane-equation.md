# Inertia of the principal part of a second-order plane equation

Consider a scalar linear equation in two real variables whose second-order terms are $a u_{xx}+2b u_{xy}+c u_{yy}$, where $a,b,c$ are real constants, not all zero. Its principal quadratic form has matrix $A=\left(\begin{smallmatrix}a&b\\ b&c\end{smallmatrix}\right)$. Under an invertible real linear change of independent variables $y=Sx$ (here $x$ and $y$ denote the old and new coordinate vectors), the new principal matrix is $SAS^{\mathsf T}$.

Put $D=ac-b^2$. Some such coordinate change, followed if necessary by multiplying the whole equation by $-1$, puts its second-order part in exactly one of the following forms. Write $(s,t)$ for the new coordinates and $v$ for the new unknown.

- If $D>0$, the form is $v_{ss}+v_{tt}$ (elliptic).
- If $D<0$, it is $v_{ss}-v_{tt}$ (hyperbolic).
- If $D=0$, it is $v_{ss}$ (rank-one, or parabolic principal part).

This classifies the second derivatives, not the lower-order terms. In particular, rank one does not supply a nonzero first derivative in the missing direction.

## Depends on

- [Quadratic form of a real square matrix](../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/quad-form.md): the quadratic form records the coefficients of the highest derivatives, including both copies of the mixed coefficient.
- [Jacobian matrix](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): the matrix of the change from old to new coordinates fixes which side carries the transpose.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the chain rule twice to $u(x)=v(Sx)$. Since $S$ is constant, the coefficient of $v_{y_k y_\ell}$ in the double sum is $\sum_{i,j}S_{ki}A_{ij}S_{\ell j}$.
- [Diagonalization of quadratic forms](../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md): over the reals the principal form is congruent to a weighted sum of two squares, with zero weights allowed. Rescale each nonzero weight to its sign. Since $\det(SAS^{\mathsf T})=(\det S)^2 D$, the determinant sign distinguishes equal nonzero signs, opposite signs, and exactly one nonzero weight; the zero matrix was excluded.
- [Sylvester's law of inertia](../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md): congruence preserves the positive, negative and zero counts. Permuting the coordinates and, if necessary, negating the whole equation gives the listed representative in each case.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=20), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.3.2, printed pp. 10–11: the coordinate-change rule after (1.3.6), the reduction to signed squares and the three planar cases on p. 11 immediately before (1.3.7)–(1.3.9). The latter equations illustrate what can accompany the second-order part.
