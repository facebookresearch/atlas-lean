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

## Expansion

Supply the verification of linear independence and of the differential equation for the full chain of functions asserted in Lebl, §3.7.2, p. 166.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.7.2, p. 166, the displayed family of linearly independent solutions for a chain of length $k$ following Example 3.7.2. The worked example is real; the same chain relations apply over the complex field.
