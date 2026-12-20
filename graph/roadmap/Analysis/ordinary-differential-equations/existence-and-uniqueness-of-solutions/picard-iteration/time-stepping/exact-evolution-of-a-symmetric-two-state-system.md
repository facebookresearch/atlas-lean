# Exact evolution matrix for the system $x'=x+2y$, $y'=2x+y$

Let $A=\begin{pmatrix}1&2\\2&1\end{pmatrix}$ be the coefficient matrix of this real linear system. The matrix taking the initial column $(x(0),y(0))^{\mathsf T}$ to the solution at time $t$ is

$$E(t)=e^{tA}=\frac12\begin{pmatrix}e^{3t}+e^{-t}&e^{3t}-e^{-t}\\e^{3t}-e^{-t}&e^{3t}+e^{-t}\end{pmatrix}.$$

In particular, for initial values $x(0)=4$ and $y(0)=2$, the solution is $x(t)=3e^{3t}+e^{-t}$ and $y(t)=3e^{3t}-e^{-t}$.

## Depends on

- [Matrix Operator](../../../linear-systems-and-fundamental-matrices/matrix-operator.md): the matrix acts on the column of initial values.
- [Transition semigroup of a continuous-time Markov chain](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md): only the definition of $e^{tA}$ for a real square matrix is used, not a rate-matrix hypothesis.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivatives in the system are with respect to time.

## Proof depends on

- [The matrix exponential is a standard matrix function](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/trace-exponential/exp-smul-eq-cfc.md): diagonalizing this symmetric matrix in the directions $(1,1)$ and $(1,-1)$ exponentiates the eigenvalues $3$ and $-1$ separately.
- [Kolmogorov backward equation](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-backward.md): the exponential curve satisfies $E'=AE$.
- [Transition function at time zero is the identity](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-zero.md): $E(0)=I$.
- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the normalized solution matrix acts on the initial column.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.8.3, Example 3.8.1, pp. 172–173 (system, diagonalization, exponential and solution from the given initial state); §3.8.1, Theorem 3.8.1, p. 169, on the solution matrix.
