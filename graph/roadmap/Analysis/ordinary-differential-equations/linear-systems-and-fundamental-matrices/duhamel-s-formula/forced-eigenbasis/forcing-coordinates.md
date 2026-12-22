# Forcing coordinates in an eigenbasis of a constant system

Let $A$ be a constant real $n\times n$ matrix with a real eigenbasis $v_1,\ldots,v_n$, where $Av_i=\lambda_i v_i$. Form the matrix $E$ with these vectors as its columns. For a given vector forcing $f(t)$ and a differentiable state $x(t)$ on an open interval, write

$$g(t)=E^{-1}f(t),\qquad \xi(t)=E^{-1}x(t).$$

Then $x'=Ax+f$ holds on the interval if and only if each scalar coordinate satisfies

$$\xi_i'(t)=\lambda_i\xi_i(t)+g_i(t),\qquad 1\le i\le n.$$

In particular, solutions of the scalar equations reconstruct the state as $x(t)=\sum_{i=1}^n v_i\xi_i(t)$. The input to the $i$-th scalar equation is the coefficient of $v_i$ in $f(t)$, not in general the $i$-th entry of $f(t)$ in the original coordinates.

## Depends on

- [Matrix Operator](../../matrix-operator.md)
- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Basis of a vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md): the chosen vectors span and have unique coordinates; no orthogonality is assumed.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the independent variable is time.

## Proof depends on

- [Coordinate functional of a basis as a continuous linear map](../../../../banach-spaces/geometry-of-banach-spaces/auerbach-bases/coord-clm.md): the rows of $E^{-1}$ extract coordinates in the fixed basis.
- [Jacobian of a linear map given by a matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-fun-mul-vec.md): the fixed change of coordinates $y\mapsto Ey$ has Jacobian $E$ at every point.
- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): composing that map with the time path gives $(E\xi)'=E\xi'$, so the coefficients of the basis vectors can be compared.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §3.9.1, “Eigenvector decomposition,” pp. 179–180: equations (3.7)–(3.9), the inverse eigenvector matrix applied to the forcing, and the resulting independent scalar equations.
