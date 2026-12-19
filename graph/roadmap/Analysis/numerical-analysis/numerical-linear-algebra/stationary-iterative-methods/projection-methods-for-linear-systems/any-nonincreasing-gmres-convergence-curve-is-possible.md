# Any nonincreasing GMRES convergence curve is possible with any nonzero spectrum

Let $n \ge 1$, let $f_0 \ge f_1 \ge \dots \ge f_{n-1} > 0$ be real numbers, and let $\lambda_1, \dots, \lambda_n$ be nonzero complex numbers, not necessarily distinct. Then there exist a matrix $A \in \mathbb{C}^{n \times n}$ with characteristic polynomial

$$
\det(zI - A) = (z - \lambda_1)(z - \lambda_2) \cdots (z - \lambda_n),
$$

so that $A$ is nonsingular and its eigenvalues, counted with algebraic multiplicity, are $\lambda_1, \dots, \lambda_n$, and a vector $b \in \mathbb{C}^n$, such that the GMRES residual norms of $Ax = b$ with initial guess $x_0 = 0$ are

$$
\rho_k(A, b) = f_k \qquad \text{for every } k = 0, 1, \dots, n - 1,
$$

and $\rho_n(A, b) = 0$. In particular $\|b\|_2 = \rho_0(A, b) = f_0$. For $n = 1$ the statement only asks for $A = (\lambda_1)$ and $|b| = f_0$. Taking $f_0 = f_1 = \dots = f_{n-1}$ and $\lambda_1 = \dots = \lambda_n = 1$ gives a system whose matrix has the single eigenvalue $1$ and on which GMRES does not reduce the residual norm during its first $n - 1$ steps.

## Depends on

- [GMRES residual norms of a complex linear system](gmres-residual-norms-of-a-complex-linear-system.md)
- [Characteristic polynomial of an operator](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Proof depends on

- [Characteristic polynomial of a companion matrix](characteristic-polynomial-of-a-companion-matrix.md)
- [The Krylov matrix of a matrix similar to a companion-form matrix](krylov-matrix-of-a-conjugated-companion-form-matrix.md)
- [GMRES residual norms from a nested orthonormal basis of the Krylov residual spaces](gmres-residual-norms-from-a-nested-orthonormal-basis.md)
- [Isomorphic modules give the same characteristic polynomials](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/charpoly-eq-of-linear-equiv.md), for the invariance of the characteristic polynomial under similarity: if $A = B C B^{-1}$, then $B$ is an isomorphism of $\mathbb{C}[z]$-modules from $\mathbb{C}^n$ with $z$ acting by $C$ to $\mathbb{C}^n$ with $z$ acting by $A$.

## Remarks

The source's claims beyond the statement above. Du, Duintjer Tebbens and Meurant (Section 1, p. 37, in the complex setting of Section 2, p. 39) state the result, crediting Arioli, Greenbaum, Pták and Strakoš; their Theorem 4.4 (p. 45) builds such a pair with the residual norms prescribed together with the harmonic Ritz values of every step, the last of which are the eigenvalues. Carson, Liesen and Strakoš (Section 3.1, pp. 266–267) give the construction for a real matrix $A$ and a real orthogonal $V$; since a real matrix has a real characteristic polynomial, their real setting covers only spectra closed under complex conjugation, such as their example with all eigenvalues equal to $1$ (this restriction is derived here). They build the system following Greenbaum, Pták and Strakoš: with $f_n = 0$, $g_j = (f_{j-1}^2 - f_j^2)^{1/2}$ for $j = 1, \dots, n$, an orthogonal matrix $V$ with columns $v_1, \dots, v_n$, $b = V (g_1, \dots, g_n)^T$, the companion matrix $C$ of $(z - \lambda_1) \cdots (z - \lambda_n)$ and $B = [\, b \;\; v_1 \;\; \cdots \;\; v_{n-1} \,]$, they take $A = B C B^{-1}$. They conclude that, in general, the spectrum by itself does not determine how GMRES converges, and that the slow curve of their example belongs to the matrix with a single eigenvalue of multiplicity $n$. Duintjer Tebbens and Meurant (Theorem 1.1, pp. 2–3 of their preprint), citing Arioli, Pták and Strakoš, state that the pairs $(A, b)$ with these residual norms and this spectrum are exactly $A = W Y C Y^{-1} W^*$ and $b = W h$, where $W$ is unitary, $h = (g_1, \dots, g_n)^T$, the first column of $Y$ is $h$ and its other $n - 1$ columns consist of a nonsingular upper triangular $(n-1) \times (n-1)$ matrix above a zero last row, and $C$ is that companion matrix.

## Sources

- A. Greenbaum, V. Pták and Z. Strakoš, Any nonincreasing convergence curve is possible for GMRES, *SIAM J. Matrix Anal. Appl.* 17 (1996), 465–469, <https://doi.org/10.1137/S0895479894275030>, Section 2, Theorem 2.1, p. 467 (not read; unverified).
- M. Arioli, V. Pták and Z. Strakoš, Krylov sequences of maximal length and convergence of GMRES, *BIT* 38 (1998), 636–643, Theorem 2.1 and Corollary 2.4 (not read; unverified).
- K. Du, J. Duintjer Tebbens and G. Meurant, Any admissible harmonic Ritz value set is possible for GMRES, *Electron. Trans. Numer. Anal.* 47 (2017), 37–56, <https://etna.ricam.oeaw.ac.at/vol.47.2017/pp37-56.dir/pp37-56.pdf>, Section 1, p. 37, for the statement with prescribed nonzero eigenvalues; Section 2, p. 39, and Definition 2.3, p. 40, for the setting ($A \in \mathbb{C}^{n \times n}$ nonsingular, the harmonic Ritz values of step $n$ being the eigenvalues); Theorem 4.4, p. 45, for a construction with $x_0 = 0$ and $b = \rho_0 e_1$.
- E. Carson, J. Liesen and Z. Strakoš, Towards understanding CG and GMRES through examples, *Linear Algebra Appl.* 692 (2024), 241–291, <https://doi.org/10.1016/j.laa.2024.04.003>, Section 3.1, pp. 266–267, for the construction with a real matrix (spectra closed under complex conjugation), the prescribed residual norms $f_0 \ge \dots \ge f_{N-1} > f_N = 0$ and the example with all eigenvalues equal to $1$; authors' copy of the published version: <https://www2.karlin.mff.cuni.cz/~strakos/download/2024_CarLieStr.pdf>.
- J. Duintjer Tebbens and G. Meurant, Any Ritz value behavior is possible for Arnoldi and for GMRES, *SIAM J. Matrix Anal. Appl.* 33 (2012), 958–978 (not read; unverified); authors' preprint, <https://gerard-meurant.fr/jdt_gm_2012.pdf>, Section 1.1, Theorem 1.1, pp. 2–3, for complex matrices with prescribed nonzero spectrum and residual norms $f(0) \ge \dots \ge f(n-1) > 0$.
- P. Matalon and N. Spillane, Any nonincreasing convergence curves are simultaneously possible for GMRES and weighted GMRES, as well as for left and right preconditioned GMRES, *Found. Comput. Math.* 26 (2026), <https://doi.org/10.1007/s10208-026-09768-4> (not read; unverified); arXiv:2506.17193v2, Section 1, Theorem 5, p. 4, which restates Greenbaum, Pták and Strakoš, Theorem 2.1, for nonzero complex eigenvalues and $x_0 = 0$. <https://arxiv.org/abs/2506.17193v2>
