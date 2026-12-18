# Exponential forcing of a system with a defective decay mode

Consider the two real state variables $x_1,x_2$ satisfying

$$
 x_1'+5x_1-3x_2=e^t,\qquad x_2'+3x_1-x_2=0,
 \qquad x_1(0)=1,\quad x_2(0)=0.
$$

Their time dependence is

$$
 x_1(t)=(1-2t)e^{-2t},\qquad
 x_2(t)=\left(\tfrac13-2t\right)e^{-2t}-\tfrac13 e^t.
$$

The matrix on the left in $x'+Px=(e^t,0)^{\mathsf T}$ has a double eigenvalue $2$ with only one independent eigenvector. Thus the linear factors in $t$ accompany the homogeneous exponential $e^{-2t}$, not the driving exponential $e^t$. Although the input is in the first equation, the $e^t$ contribution to this solution appears only in the second component.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the prime denotes the first derivative in the real time variable.
- [Matrix Operator](../../matrix-operator.md)
- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

- [Duhamel's formula (variation of constants)](../../../duhamel-variation-of-constants.md): the constant-matrix integrating factor in (3.6) gives $x(t)=e^{-tP}\bigl(x(0)+\int_0^t e^{sP}(e^s,0)^{\mathsf T}\,ds\bigr)$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the two components to integrate are $(1+3s)e^{3s}$ and $3s e^{3s}$.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§3.9.1, equation (3.6) and Example 3.9.1, p. 178](https://www.jirka.org/diffyqs/diffyqs.pdf#page=178), [solution and checks, p. 179](https://www.jirka.org/diffyqs/diffyqs.pdf#page=179). The two matrix exponentials are supplied for the reader to check. The text computes the solution and verifies the first equation; it assigns substitution into the second equation and the initial conditions.
