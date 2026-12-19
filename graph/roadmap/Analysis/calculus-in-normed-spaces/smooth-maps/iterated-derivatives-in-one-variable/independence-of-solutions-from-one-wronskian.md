# Testing independence of solutions at one point

Let $u_1,\ldots,u_n$ be real $C^n$ solutions of the same equation $u^{(n)}+\sum_{j=0}^{n-1}q_j u^{(j)}=0$ on an open interval $I$, with $n\ge1$ and continuous real coefficients. For every $s\in I$,

$$
W(u_1,\ldots,u_n)(s)\ne 0
\quad\Longleftrightarrow\quad
u_1,\ldots,u_n\text{ are linearly independent over }\mathbb R\text{ on }I.
$$

Thus this test uses the values and the first $n-1$ derivatives at just one point.

## Depends on

- [Wronskian](wronskian.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Abel’s identity for solutions of a scalar linear equation](abel-identity-for-scalar-solutions.md)
- [A linearly dependent family has vanishing Wronskian](wronskian-eq-zero-of-not-linear-independ.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Scalar solutions with prescribed initial data](scalar-solutions-with-prescribed-initial-data.md)
- [Left null vectors and the determinant over an integral domain](left-null-vectors-and-the-determinant.md)

## Expansion

- Prove that every real linear combination of solutions of $u^{(n)}+\sum_{j=0}^{n-1}q_ju^{(j)}=0$ is again a solution (stated without proof in Teschl, 2012, §3.5, p. 87).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=99), AMS Graduate Studies in Mathematics 140, §3.5, pp. 87–88, the initial data (3.103) and the assertion following (3.110); §3.4, pp. 81–83, Theorems 3.9–3.10 and Lemma 3.11.
