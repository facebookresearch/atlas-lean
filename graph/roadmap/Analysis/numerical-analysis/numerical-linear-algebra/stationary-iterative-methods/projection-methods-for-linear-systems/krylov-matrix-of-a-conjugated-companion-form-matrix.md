# The Krylov matrix of a matrix similar to a companion-form matrix

Let $n \ge 1$, let $e_1, \dots, e_n$ be the standard basis of $\mathbb{C}^n$, let $B \in \mathbb{C}^{n \times n}$ be nonsingular, and let $C \in \mathbb{C}^{n \times n}$ satisfy $C e_j = e_{j+1}$ for $1 \le j \le n - 1$, its last column $C e_n$ being arbitrary. Put $A = B C B^{-1}$ and $b = B e_1$. Then

$$
A^j b = B e_{j+1} \qquad \text{for } j = 0, 1, \dots, n - 1,
$$

that is, the Krylov matrix $\bigl[\, b \;\; Ab \;\; \cdots \;\; A^{n-1} b \,\bigr]$ equals $B$. Consequently the Krylov subspaces of $A$ and $b$ are $\mathcal{K}_k(A, b) = \operatorname{span}\{B e_1, \dots, B e_k\}$ for $1 \le k \le n$, and $A\mathcal{K}_k(A, b) = \operatorname{span}\{B e_2, \dots, B e_{k+1}\}$ for $1 \le k \le n - 1$. For $n = 1$ the statement reduces to $b = B e_1$ and $\mathcal{K}_1(A, b) = \mathbb{C}$.

## Depends on

- [GMRES residual norms of a complex linear system](gmres-residual-norms-of-a-complex-linear-system.md), for the Krylov subspaces $\mathcal{K}_k(A, b)$.

## Proof depends on

None.

## Related topics

- [Krylov matrix](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/krylov-matrix.md): the real Krylov matrix $[\, r \mid Ar \mid \cdots \mid A^{k-1} r \,]$.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Section 5.1, Lemma 5.1.3 and its proof, p. 184: for a pair $(A, b)$ over a field, $A R(A, b) = R(A, b) A^\dagger$ and $b = R(A, b) e_1$, where $R(A, b) = [\, b \; Ab \; \cdots \; A^{n-1} b \,]$ and $A^\dagger$ is a companion-form matrix with $R(A^\dagger, e_1) = I$. Transporting $R(C, e_1) = I$ through the similarity $A = B C B^{-1}$ is derived here.
- J. Duintjer Tebbens and G. Meurant, Any Ritz value behavior is possible for Arnoldi and for GMRES, *SIAM J. Matrix Anal. Appl.* 33 (2012), 958–978 (not read; unverified); authors' preprint, <https://gerard-meurant.fr/jdt_gm_2012.pdf>, Lemma 3.2 and its proof, pp. 10–11: for $A = W Y C Y^{-1} W^*$ and $b = W h$ with $W$ unitary, $Y$ nonsingular with first column $h$ and $C$ a companion matrix, the Krylov matrix of $A$ and $b$ is $W Y$.
