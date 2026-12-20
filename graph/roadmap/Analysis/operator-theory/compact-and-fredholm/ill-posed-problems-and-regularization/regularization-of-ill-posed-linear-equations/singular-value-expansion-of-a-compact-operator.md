# Singular value expansion of a compact operator

Let $H_1$ and $H_2$ be real Hilbert spaces, and let $A : H_1 \to H_2$ be a compact bounded linear operator. Then there are an index set $I = \{n \in \mathbb{N} : 1 \le n \le r\}$, where $r \in \{0, 1, 2, \dots\} \cup \{\infty\}$ is the rank of $A$, orthonormal families $(v_n)_{n \in I}$ in $H_1$ and $(u_n)_{n \in I}$ in $H_2$, and numbers $s_1 \ge s_2 \ge \dots > 0$ with $s_n \to 0$ when $r = \infty$, such that

$$A x = \sum_{n \in I} s_n \langle x, v_n \rangle\, u_n \qquad (x \in H_1),$$

the series converging in $H_2$, and

$$A v_n = s_n u_n, \qquad A^* u_n = s_n v_n \qquad (n \in I).$$

The closed span of $(v_n)$ is $(\ker A)^\perp$ and the closed span of $(u_n)$ is the closure of the range of $A$. The family $(s_n, u_n, v_n)_{n \in I}$ is a *singular system* of $A$: the $s_n^2$ are eigenvalues of $A^* A$ for the orthonormal eigenvectors $v_n$ given by the spectral theorem, in decreasing order, and $u_n = A v_n / s_n$. For matrices this is the [singular value decomposition](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/README.md).

**Proof.** $A^* A$ is compact, self-adjoint and positive. By the spectral theorem for compact self-adjoint operators, the closure of its range is the closed span of its eigenspaces for nonzero eigenvalues, which are positive and can be enumerated in decreasing order with finite multiplicities, accumulating only at $0$; choose an orthonormal eigenbasis $(v_n)$ of that closure, with eigenvalues $s_n^2$. Then $\langle A v_n, A v_m \rangle = \langle A^* A v_n, v_m \rangle = s_n^2 \delta_{nm}$, so $u_n = A v_n / s_n$ are orthonormal and $A^* u_n = s_n v_n$. Since $\ker A = \ker A^* A$ is the orthogonal complement of the closure of the range of $A^* A$, expanding $x$ in $(v_n)$ plus a kernel component gives the series for $A x$.

## Expansion

Statement prerequisites:

Its statement uses only the notions recalled above.

Proof prerequisites:

- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md)
- [Maximum principle as a sequence in infinite dimension](../../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/exists-ordered-eigenvalue-sequence.md), for the decreasing enumeration of the nonzero eigenvalues of $A^* A$.

## Sources

- C. Clason, *Regularization of Inverse Problems*, lecture notes, arXiv:2001.00617v2 (8 February 2021), <https://arxiv.org/abs/2001.00617v2>: §2.3, Theorem 2.5 (the compact self-adjoint spectral theorem, applied here to the positive operator $A^*A$); §3.2, Theorem 3.9 and its proof (pp. 21–23), the orthonormal singular families, their closed spans, the two identities (3.9), the convergent expansion (3.10)–(3.11), and the construction $s_n^2 v_n=A^*A v_n$, $u_n=Av_n/s_n$. The notes work over real Hilbert spaces (§§1.1 and 2.1).

- B. Jin, *Computational Inverse Problems*, lecture slides, Chinese University of Hong Kong, autumn 2024, Lecture 2, <https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect2.pdf>: slide 4 (Review: singular system), the characterization of compact operators by a singular system and the identities $A v_n = s_n u_n$, $\overline{\operatorname{range}(A)} = \overline{\operatorname{span}}(u_n)$, $(\ker A)^\perp = \overline{\operatorname{span}}(v_n)$.
