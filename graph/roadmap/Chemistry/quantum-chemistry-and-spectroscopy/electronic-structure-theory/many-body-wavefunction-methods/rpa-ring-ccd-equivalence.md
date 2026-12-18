# Equivalence of RPA and Ring Coupled-Cluster Doubles

The direct random-phase-approximation correlation energy equals the ring coupled-cluster doubles energy, whose amplitude matrix is the stabilizing solution of a Riccati equation built from the RPA eigenvectors.

Let $A$ and $B$ be real symmetric $n \times n$ matrices, indexed by occupied-virtual pairs, such that the $2n \times 2n$ matrix with blocks $A, B$ in the first row and $B, A$ in the second is positive definite; equivalently $A + B$ and $A - B$ are positive definite. The RPA eigenvalue problem is

$$
\begin{pmatrix} A & B \\ -B & -A \end{pmatrix} \begin{pmatrix} X \\ Y \end{pmatrix} = \begin{pmatrix} X \\ Y \end{pmatrix} \Omega .
$$

**Theorem.** (i) There exist real $n \times n$ matrices $X, Y$ and $\Omega = \mathrm{diag}(\omega_1, \dots, \omega_n)$ with all $\omega_k > 0$ solving the RPA problem with $X^{\mathsf{T}} X - Y^{\mathsf{T}} Y = I$ and $X^{\mathsf{T}} Y = Y^{\mathsf{T}} X$; the $\omega_k^2$ are the eigenvalues of $(A - B)^{1/2} (A + B) (A - B)^{1/2}$, and $X$ is invertible.

(ii) The matrix $T = Y X^{-1}$ is symmetric and solves the ring-CCD amplitude equation

$$
B + AT + TA + TBT = 0,
$$

and it is the unique solution of this equation for which every eigenvalue of $A + BT$ has positive real part.

(iii) The RPA correlation energy equals the ring-CCD correlation energy:

$$
\frac{1}{2} \mathrm{Tr}(\Omega - A) = \frac{1}{2} \mathrm{Tr}(BT) .
$$

## Context

This identity connects the plasmon formula of the random-phase approximation, central to modern dispersion-capable correlation methods, with coupled-cluster theory. It makes RPA amenable to coupled-cluster machinery and explains its size extensivity.

## Depends on

None.

## Proof depends on

None.

## Expansion

Set $K = A - B$, $M = K^{1/2}(A+B)K^{1/2}$ with orthogonal eigenvectors $Z$ and eigenvalues $\omega^2$, and define $X \pm Y$ by $X + Y = K^{1/2} Z \omega^{-1/2}$ and $X - Y = K^{-1/2} Z \omega^{1/2}$; one checks the RPA equations, the relations $(X+Y)^{\mathsf{T}}(X-Y) = (X-Y)^{\mathsf{T}}(X+Y) = I$ that give the normalization and symmetry of $X^{\mathsf{T}}Y$, and $X = \frac{1}{2} K^{-1/2}(K + Z\omega Z^{\mathsf{T}}) Z \omega^{-1/2}$, invertible as a positive-definite sum. The first block row gives $A + BT = X\Omega X^{-1}$ and the second gives $-B - AT = T X \Omega X^{-1}$, which combine into the Riccati equation, and taking traces of the first gives (iii). Uniqueness follows because the graph of any Riccati solution is an invariant subspace of the RPA matrix on which it acts as $A + BT$, and the invariant subspace for the positive eigenvalues is unique. A fully rigorous proof requires square roots of positive-definite matrices, the spectral theorem for symmetric matrices, and invariant-subspace uniqueness for distinct spectral sets.

## Sources

- [G. E. Scuseria, T. M. Henderson and D. C. Sorensen, The ground state correlation energy of the random phase approximation from a ring coupled cluster doubles approach, J. Chem. Phys. 129 (2008) 231101](https://doi.org/10.1063/1.3043729)
