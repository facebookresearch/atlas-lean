# Characteristic polynomial of a companion matrix

Let $n \ge 1$, let $a_0, \dots, a_{n-1} \in \mathbb{C}$, and let $q(z) = z^n + a_{n-1} z^{n-1} + \dots + a_1 z + a_0$. The companion matrix of $q$ is the $n \times n$ matrix

$$
C_q = \begin{pmatrix}
0 & 0 & \cdots & 0 & -a_0 \\
1 & 0 & \cdots & 0 & -a_1 \\
0 & 1 & \cdots & 0 & -a_2 \\
\vdots & & \ddots & & \vdots \\
0 & 0 & \cdots & 1 & -a_{n-1}
\end{pmatrix},
$$

that is, with $e_1, \dots, e_n$ the standard basis of $\mathbb{C}^n$, $C_q e_j = e_{j+1}$ for $1 \le j \le n - 1$ and $C_q e_n = -\sum_{i=0}^{n-1} a_i e_{i+1}$; for $n = 1$, $C_q = (-a_0)$. The characteristic polynomial of $C_q$ is $q$:

$$
\det(zI - C_q) = q(z) \qquad \text{for every } z \in \mathbb{C}.
$$

## Depends on

- [Characteristic polynomial of an operator](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md), here of the operator $x \mapsto C_q x$ on $\mathbb{C}^n$.

## Proof depends on

- [Characteristic polynomial of the transpose of an endomorphism of a finite free module](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/charpoly-dual-transpose.md), for passing from the controller form of the source to its transpose $C_q$: the transpose of a matrix is the matrix of the transposed map in the dual basis.

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Section 5.1, Lemma 5.1.3, p. 184 (the matrix $A^\dagger$, which is $C_q$ with $\alpha_{i+1} = -a_i$), Definition 5.1.5, p. 184, and Lemma/Exercise 5.1.6, p. 185 (the controller form $A^\flat$, the transpose of $A^\dagger$, has characteristic polynomial $s^n - \alpha_n s^{n-1} - \dots - \alpha_1$). Passing from $A^\flat$ to its transpose $C_q$, which has the same determinant of $zI$ minus it, is derived here.
