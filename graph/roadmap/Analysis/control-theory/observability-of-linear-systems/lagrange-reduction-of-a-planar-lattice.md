# Lagrange reduction of a planar lattice and the bound on its rows

Let $\Lambda=\mathbb Zk_1+\mathbb Zk_2$ with $k_1,k_2\in\mathbb R^2$ linearly independent.

1. $\Lambda$ has a basis $u,v$ such that, with $A=|u|^2$, $B=|v|^2$ and $d=u\cdot v$, one has $0<A\le B$ and $0\le2d\le A$ (a *reduced basis*).
2. For any basis $u,v$ with $A>0$ and all integers $m,n$,

    $$|mu+nv|^2=A\Bigl(m+\frac{nd}{A}\Bigr)^2+n^2\Bigl(B-\frac{d^2}{A}\Bigr).$$

3. If $u,v$ is reduced, then $|mu+nv|^2\ge4B-A$ for all integers $m$ and all integers $n$ with $|n|\ge2$.

## Depends on

- Planar lattices, bases, and the Euclidean inner product and norm of $\mathbb R^2$ (plain text).

## Proof depends on

- [Positive definiteness of a Gram matrix and linear independence](../../../LinearAlgebra/positive-definite-matrices/gram-matrices/positive-definiteness-of-a-gram-matrix-and-linear-independence.md): the Gram matrix of $k_1,k_2$ is positive definite.
- [Finite set Of le](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/finite-set-of-le.md): with the Gram matrix of $k_1,k_2$, only finitely many lattice vectors lie in a ball, so a shortest nonzero vector and a shortest vector outside a line exist.
- The strict triangle inequality $|a+b|<|a|+|b|$ for linearly independent $a,b$, and $d^2\le A^2/4$ for a reduced basis (plain text).

## Expansion

- Formalize the existence of a reduced basis of a planar lattice and the lower bound $4B-A$ on the rows $|n|\ge2$.

## Sources

- The result is derived here.
