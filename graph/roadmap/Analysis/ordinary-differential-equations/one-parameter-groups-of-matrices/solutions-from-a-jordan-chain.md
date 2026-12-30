# Solutions of a constant linear system from a Jordan chain

For $K=\mathbb R$ or $K=\mathbb C$, let $A$ be a constant $n\times n$ matrix over $K$ and let $v_1,\ldots,v_k\in K^n$ be a Jordan chain (a chain of generalized eigenvectors) at $\lambda\in K$, with the eigenvector first. For each $j=1,\ldots,k$, define the vector-valued function of real time

$$
x_j(t)=e^{\lambda t}\sum_{r=0}^{j-1}\frac{t^r}{r!}\,v_{j-r}.
$$

Here $0!=1$ and $r!=1\cdot2\cdots r$ for $r\geq1$. The $k$ functions are linearly independent solutions of $x'=Ax$, with independence taken over $K$.

## Depends on

- [Homogeneous first-order system with constant matrix coefficients](homogeneous-system-with-a-constant-coefficient-matrix.md)
- [Chain of generalized eigenvectors at one eigenvalue](chain-of-generalized-eigenvectors.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): the family consists of functions of time.
- [Exp Solution](../stability-and-bifurcation/stability-of-linear-systems/instability-of-linear-delay-equations/exp-solution.md): the vector exponentials $e^{\lambda t}v_{j-r}$.
- [The recursive factorial function](../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)

## Proof depends on

- [Exponential of a time-scaled Jordan block](exponential-of-a-jordan-block.md): for the size-$k$ block $J$ at $\lambda$ and the matrix $V=[v_1\,\cdots\,v_k]$, column $j$ of $V\exp(tJ)$ is $x_j(t)$.
- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md): the chain relations give $AV=VJ$, with $V$ possibly rectangular. The corresponding exponential identity is $\exp(tA)V=V\exp(tJ)$.
- [Derivative of the exponential curve in a Banach algebra](derivative-of-the-exponential-curve-in-a-banach-algebra.md): the real-time derivative of $\exp(tA)$ is $\exp(tA)A=A\exp(tA)$, using the same intertwining result for $A$ commuting with $tA$.
- [Independence of Jordan chains](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/independence-of-jordan-chains.md): one chain for $A-\lambda I_n$ with $v_1\ne 0$.
- [Linear independence detected by a linear map](../../../LinearAlgebra/bases-and-dimension/linear-independence/independence-from-a-linear-image.md): evaluation at time zero is $K$-linear and $x_j(0)=v_j$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.7.2, p. 166, the displayed family of linearly independent solutions for a chain of length $k$ following Example 3.7.2. The worked example is real; the same chain relations apply over the complex field.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=166), ed. 6, version 6.12 (11 December 2026), §3.7.2, p. 166, the chain relations and solution family after Example 3.7.2.
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=77), author's preliminary version of AMS Graduate Studies in Mathematics 140 (2012), §3.2, (3.30) and the following paragraph, p. 66 (the solution map from initial data), and (3.42), p. 70 (the exponential of one Jordan block).
