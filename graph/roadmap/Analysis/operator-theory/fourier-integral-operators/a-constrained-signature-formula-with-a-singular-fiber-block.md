# A constrained signature formula with a singular fiber block

Let $n,N$ be nonnegative integers. Let $A,S$ be symmetric real $n\times n$ matrices, $C$ a symmetric real $N\times N$ matrix and $B$ a real $n\times N$ matrix. Assume that $(B^{\mathsf T},C)$ has rank $N$, without requiring $C$ to be invertible. Put

$$
\lambda=\{(x,Ax+B\theta):x\in\mathbb R^n,\ \theta\in\mathbb R^N,\ B^{\mathsf T}x+C\theta=0\},
\qquad Q_S=\begin{pmatrix}A-S&B\\ B^{\mathsf T}&C\end{pmatrix}.
$$

Then $\lambda$ is Lagrangian in $\mathbb R^n\times\mathbb R^n$: it has dimension $n$ and the form $\omega((x,\xi),(y,\eta))=\langle x,\eta\rangle-\langle y,\xi\rangle$ vanishes on it. Write $W$ for its projection onto the first factor. For $x\in W$ the value

$$
q_S(x)=\langle x,\xi-Sx\rangle,\qquad (x,\xi)\in\lambda,
$$

is independent of the choice of $\xi$ and defines a quadratic form on $W$. For a real symmetric form or matrix write $\operatorname{sgn}$ for the number of positive squares minus the number of negative squares after diagonalization, ignoring zero squares. Then

$$
\operatorname{sgn} Q_S=\operatorname{sgn} C+\operatorname{sgn} q_S,
\qquad Q_S\text{ is invertible}\quad\Longleftrightarrow\quad
\lambda\cap\{(x,Sx):x\in\mathbb R^n\}=\{0\}.
$$

If $W=\{0\}$, its quadratic form has signature zero.

## Depends on

- [Rank of a matrix](../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Standard Symplectic Form](../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md)
- [Is Lagrangian](../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian.md)
- [Quadratic form of a real square matrix](../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/quad-form.md)
- [Diagonalization of quadratic forms](../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md)

## Proof depends on

- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Is Lagrangian iff is Totally Isotropic and two mul finrank eq](../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/is-lagrangian-iff-is-totally-isotropic-a-2.md)
- [Dimension of the orthogonal complement in a finite-dimensional real or complex inner product space](../../hilbert-spaces/orthogonal-complement-dimension.md)
- [Schur complement of an invertible block](../../../LinearAlgebra/matrix-decompositions/block-elimination-by-schur-complements/schur.md): use the restriction of $C$ to $(\ker C)^\perp$.
- [Sylvester's law of inertia](../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md)

## Expansion

- Separate the invertible part of $C$ from the pairing of $\ker C$ with the orthogonal complement of $W$.
- Identify the kernel of $Q_S$ with the intersection of $\lambda$ and the graph of $S$.

## Sources

- L. Hörmander, *Fourier integral operators. I*, *Acta Mathematica* 127 (1971), 79–183, <https://doi.org/10.1007/bf02392052>, Sections 3.2–4.2 (not read; unverified), for the phase signature context.
- The constrained formula is derived here.
