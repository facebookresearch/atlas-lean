# Recovering a cyclic projection pair from alternating norms

Start with a unit vector $v$ fixed by an orthogonal projection $P$ on a complex Hilbert space. Apply another orthogonal projection $Q$, then $P$, then $Q$, and so on, **without renormalizing**. Let $a_n$ be the squared norm after $n$ individual projections, so $a_0=1$. A real infinite sequence is such a record exactly when $a_0=1$ and

$$\sum_{j=0}^k(-1)^j\binom{k}{j}a_{n+j}\ge0\qquad(n,k\ge0).$$

The record determines the ordered pair $(P,Q)$ and its designated vector $v$ up to simultaneous unitary equivalence on their cyclic space, the closed span of all words in $P,Q$ applied to $v$, including the empty word. It says nothing about an orthogonal reducing summand not seen by $v$. Let $\mu$ be the unique probability on $[0,1]$ with moments $a_n$. The cyclic space is explicitly

$$L^2([0,1],\mu)\ \oplus\ L^2((0,1),\mu),$$

with $v=(1,0)$, $P$ the projection onto the first summand, and $Q(f,g)=(tf+hg,\ hf+(1-t)g)$, where $h(t)=\sqrt{t(1-t)}$; at $t\in\{0,1\}$, where $h=0$ and the second summand has no fiber, only $tf$ remains. It is finite-dimensional exactly when $\mu$ has finite support. Every interior support point then contributes two dimensions, and each endpoint of positive mass contributes one.

**Sharp prediction from a finite record.** Given a feasible prefix $a_0,\ldots,a_{d-1}$ of length $d\ge1$, insert a trial $a_d=y$. Define two real symmetric blocks, indexed starting at zero:

- If $d=2m$ ($m\ge1$), take $L=(a_{i+j})_{i,j=0}^m$ and $U=(a_{i+j+1}-a_{i+j+2})_{i,j=0}^{m-1}$.
- If $d=2m+1$, take $L=(a_{i+j+1})_{i,j=0}^m$ and $U=(a_{i+j}-a_{i+j+1})_{i,j=0}^m$.

In each case only the bottom-right entry of each block depends on $y$. Write $L=\left(\begin{smallmatrix}L_0&l\\l^\top&y\end{smallmatrix}\right)$ and $U=\left(\begin{smallmatrix}U_0&u\\u^\top&a_{d-1}-y\end{smallmatrix}\right)$. The exact **closed interval** of possible next energies is

$$\big[l^\top L_0^+l,\quad a_{d-1}-u^\top U_0^+u\big].$$

Here ${}^+$ inverts the positive eigenvalues and is zero on the kernel; an empty leading block contributes zero. Every value in the interval, including either endpoint and any forced singleton, has a finite-dimensional realization. More generally, without assuming prefix feasibility, the whole proposed list through $a_d$ is feasible exactly when $a_0=1$ and $L,U$ are positive semidefinite.

## Depends on

- [Moment sequences of positive measures on the cube](../hausdorff-moment-problem/is-positive-moment-configuration.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Hausdorff moment determinacy on [0, 1]](measure-eq-of-forall-integral-pow-eq.md)
- [Pseudoinverse of a linear map](../../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)

## Proof depends on

- [Hausdorff positivity criterion](../hausdorff-moment-problem/hausdorff-positivity.md)
- [Self-duality of the PSD cone and generalized Schur complement equivalence](../../../convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/verifiable-dcp-and-conic-optimization-modeling/psd-cone-self-duality-and-generalized-schur-complement.md)

## Expansion

- The two-projection model: on $L^2([0,1],\mu)\oplus L^2((0,1),\mu)$ the map $Q$ above is an orthogonal projection, $PQP$ is multiplication by $t$ on the first summand, and $v=(1,0)$ is cyclic.
- Two pointed pairs of projections whose word vectors have the same Gram entries are unitarily equivalent on their cyclic spaces.
- Every real polynomial $p$ of degree at most $d$ that is nonnegative on $[0,1]$ is $\sum_kg_k^2+t(1-t)\sum_kh_k^2$ with $\deg g_k\le m$, $\deg h_k\le m-1$ if $d=2m$, and $t\sum_kg_k^2+(1-t)\sum_kh_k^2$ with all degrees at most $m$ if $d=2m+1$, for real polynomials $g_k,h_k$.
- Truncated Hausdorff moment problem: $a_0=1,\ldots,a_d$ are the first moments of a probability on $[0,1]$ exactly when the functional $t^i\mapsto a_i$ is nonnegative on the polynomials of degree at most $d$ nonnegative on $[0,1]$, and then of one with at most $d+1$ atoms.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), §1.3, (1.29), printed p. 50, for idempotence and self-adjointness of orthogonal projections. Proving that these identities characterize orthogonal projections is posed as an exercise in Problem 1.6, printed p. 51.
- The main result is derived here.
