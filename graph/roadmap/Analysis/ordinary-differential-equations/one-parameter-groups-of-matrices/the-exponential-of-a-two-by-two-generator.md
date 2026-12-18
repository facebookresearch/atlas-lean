# The exponential of a two-by-two generator

For a complex matrix $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}$, write $I$ for the two-by-two identity and put

$$\delta=(a+d)/2,\qquad \gamma=(a-d)/2,\qquad B=A-\delta I=\begin{pmatrix}\gamma&b\\c&-\gamma\end{pmatrix}.$$

Choose $\Delta$ with $\Delta^2=\gamma^2+bc$. The time-one solution matrix of $x'=Ax$ is

$$\exp(A)=e^\delta\bigl(\cosh(\Delta)I+S(\Delta) B\bigr),\qquad S(\Delta)=\begin{cases}\sinh(\Delta)/\Delta,&\Delta\ne0,\\1,&\Delta=0.\end{cases}$$

Here $\cosh z=(e^z+e^{-z})/2$ and $\sinh z=(e^z-e^{-z})/2$. Both coefficients of $I$ and $B$ are unchanged if the other square root is used. When $\Delta=0$, the formula is $e^\delta(I+B)$; it does not require $B=0$.

## Depends on

- [Exponential curves are one-parameter groups](is-one-parameter-group-exp-smul.md): the matrix exponential gives the time-one map.
- [Complex hyperbolic sine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)
- [Homogeneous first-order system with constant matrix coefficients](homogeneous-system-with-a-constant-coefficient-matrix.md)
- [Complex hyperbolic cosine](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md)

## Proof depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the scalar matrix $\delta I$ commutes with $B$. Its exponential is $e^\delta I$, so it remains to compute $\exp B$. Matrix multiplication gives $B^2=(\gamma^2+bc)I$. Thus $B^{2k}=\Delta^{2k}I$ and $B^{2k+1}=\Delta^{2k}B$. Group the absolutely convergent matrix exponential series by parity. The even coefficients sum to $\cosh\Delta$; the odd coefficients multiplying $B$ sum to $S(\Delta)$, whose constant term is $1$.

## Related topics

- [Exponential of a nilpotent matrix](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/matrix-exp-eq-sum-of-is-nilpotent.md): if the discriminant vanishes, it is the trace-free part $B$, not necessarily $A$, whose square is zero.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=74), author-hosted preliminary edition, AMS Graduate Studies in Mathematics 140, §3.1, two-dimensional example (3.20)–(3.22), including the zero-discriminant convention and the even/odd power calculation, printed p. 63. For the exponential as the solution matrix see (3.6)–(3.7), p. 60.
- Pinned Mathlib: [matrix exponential of a sum of commuting matrices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/MatrixExponential.lean#L128-L132) and [the even and odd complex scalar series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L124-L135).
