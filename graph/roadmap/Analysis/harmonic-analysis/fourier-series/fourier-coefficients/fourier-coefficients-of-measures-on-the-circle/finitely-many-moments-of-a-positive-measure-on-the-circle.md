# Finitely many moments of a positive measure on the circle

Let $N\ge0$, let $c_0\in\mathbb R$ and $c_1,\dots,c_N\in\mathbb C$, and put $c_{-k}=\overline{c_k}$ for $1\le k\le N$. Let $A$ be the Hermitian Toeplitz matrix

$$
A=(c_{k-j})_{0\le j,k\le N}.
$$

**Theorem.** There is a finite positive Borel measure $\nu$ on $\mathbb T=\mathbb R/2\pi\mathbb Z$ with

$$
\int_{\mathbb T}e^{ikx}\,d\nu(x)=c_k\qquad\text{for }-N\le k\le N
$$

if and only if $A$ is positive semidefinite, that is, $\sum_{j,k}\overline{x_j}\,c_{k-j}\,x_k\ge0$ for all $x\in\mathbb C^{N+1}$. In this case there is such a $\nu$ that is a sum of $\operatorname{rank}A$ point masses with positive weights at different points, and no such $\nu$ is a sum of fewer point masses.

## Depends on

- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md)

## Proof depends on

- [Positive elements are the squares of positive elements](../../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md), for a positive semidefinite square root of $A$, whose columns have the Gram matrix $A$
- [Spectral theorem for normal matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md), for a unitary matrix
- [Dimension of the orthogonal complement in a finite-dimensional real or complex inner product space](../../../../hilbert-spaces/orthogonal-complement-dimension.md), for the extension of an isometry between two subspaces to a unitary map (`LinearIsometry.extend` in Mathlib)

## Expansion

The proof extends the shift $v_j\mapsto v_{j+1}$ of the columns of the square root to a unitary map, whose eigenvalues are the atoms. A source check looks for the theorem, with the number of atoms, in the articles below or in a book on Toeplitz forms.

## Sources

- C. Carathéodory, *Über den Variabilitätsbereich der Fourierschen Konstanten von positiven harmonischen Funktionen*, Rendiconti del Circolo Matematico di Palermo 32 (1911), 193–217, as background.
- O. Toeplitz, *Über die Fouriersche Entwickelung positiver Funktionen*, Rendiconti del Circolo Matematico di Palermo 32 (1911), 191–192, as background.

The statement in this form and its proof are derived here.
