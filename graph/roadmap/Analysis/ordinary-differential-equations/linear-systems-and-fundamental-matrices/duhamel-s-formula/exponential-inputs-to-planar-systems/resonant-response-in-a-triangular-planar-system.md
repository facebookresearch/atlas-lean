# Resonant exponential response in a triangular planar system

For real $x_1,x_2$ consider the forced system

$$
 x_1'=-x_1+e^t,\qquad x_2'=-2x_1+x_2+t.
$$

One particular solution is $x_1(t)=e^t/2$ and $x_2(t)=-te^t-t-1$. With no initial values prescribed, the general solution is

$$
 x_1(t)=\tfrac12 e^t+c_1 e^{-t},\qquad
 x_2(t)=-te^t-t-1+c_1 e^{-t}+c_2 e^t,
$$

where $c_1,c_2$ are arbitrary real constants. In the particular solution, the first component requires an $e^t$ term, while the coupling to the second component produces a $te^t$ term. Keeping only the time-multiplied exponential in a vector trial solution would miss the first component.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the prime denotes the first derivative in the real time variable.
- [Matrix Operator](../../matrix-operator.md)
- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../fundamental-matrix-linear-system.md): the two independent homogeneous columns are $e^{-t}(1,1)^{\mathsf T}$ and $e^t(0,1)^{\mathsf T}$. Adding their linear combinations to one particular solution yields the displayed family.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§3.9.1, Example 3.9.3, p. 182](https://www.jirka.org/diffyqs/diffyqs.pdf#page=182) (forced system and homogeneous modes), [coefficient comparison, p. 183](https://www.jirka.org/diffyqs/diffyqs.pdf#page=183), [general solution, p. 184](https://www.jirka.org/diffyqs/diffyqs.pdf#page=184). The worked comparison retains both exponential terms. Exercise 3.9.2 asks for substitution checks and is not a separate result.
