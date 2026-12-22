# General solution of a three-dimensional system with a two-vector chain

Consider $x'=Ax$ on $\mathbb R^3$ with constant coefficient matrix

$$
A=\begin{pmatrix}2&-5&0\\0&2&0\\-1&4&1\end{pmatrix}.
$$

At eigenvalue $1$ take $u=(0,0,1)^{\mathsf T}$. At eigenvalue $2$ take the chain $v=(1,0,-1)^{\mathsf T}$, $w=(1/5,-1/5,0)^{\mathsf T}$. The solutions are precisely the functions

$$
x(t)=c_1 e^t u+c_2 e^{2t}v+c_3 e^{2t}(w+t v),\qquad c_1,c_2,c_3\in\mathbb R.
$$

## Depends on

- [Homogeneous first-order system with constant matrix coefficients](homogeneous-system-with-a-constant-coefficient-matrix.md)
- [Chain of generalized eigenvectors at one eigenvalue](chain-of-generalized-eigenvectors.md)
- [Real Exp Solution](../stability-and-bifurcation/stability-of-linear-systems/instability-of-linear-delay-equations/real-exp-solution.md): the real scalar exponentials multiplying the indicated vectors.

## Proof depends on

- [Solutions of a constant linear system from a Jordan chain](solutions-from-a-jordan-chain.md): a single eigenvector at $1$ and a two-vector chain at $2$ supply the three solutions.
- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): uniqueness from initial data for the real system, as used in the spanning step.

## Expansion

- Prove that $(A - I)u = 0$ (stated without proof in Lebl, 2026, Section 3.7.2, Example 3.7.2, pp. 165–166).
- Prove that $(A - 2I)v = 0$ (Lebl, 2026, Section 3.7.2, Example 3.7.2, pp. 165–166).
- Prove that $(A - 2I)w = v$ (Lebl, 2026, Section 3.7.2, Example 3.7.2, pp. 165–166).
- Prove that the functions $e^t u$, $e^{2t} v$ and $e^{2t}(w + t v)$ are linearly independent (used without proof in Lebl, 2026, Section 3.7.2, Example 3.7.2, pp. 165–166).
- Prove that every linear combination of solutions of a linear homogeneous system $x' = Px$ is a solution (stated without proof in Lebl, 2026, Section 3.3, Theorem 3.3.1, p. 137).
- Prove that if $x_1, \dots, x_n$ are linearly independent solutions of a linear homogeneous system $x' = Px$ of $n$ equations, then every solution is a linear combination of $x_1, \dots, x_n$ (stated without proof in Lebl, 2026, Section 3.3, Theorem 3.3.1, p. 137).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.7.2, Example 3.7.2, pp. 165–166 (coefficient matrix, chain and general solution).
