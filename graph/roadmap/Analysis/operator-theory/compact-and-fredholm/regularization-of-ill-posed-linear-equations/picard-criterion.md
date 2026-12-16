# Picard criterion

Let $H_1$ and $H_2$ be real Hilbert spaces. Let $A : H_1 \to H_2$ be a compact bounded linear operator with [singular system](singular-value-expansion-of-a-compact-operator.md) $(s_n, u_n, v_n)_{n \in I}$, and let $P$ be the orthogonal projection of $H_2$ onto the closure of the range of $A$.

**Theorem** (Picard). For $y \in H_2$, the equation $A x = y$ has a solution if and only if

$$y = P y \qquad \text{and} \qquad \sum_{n \in I} \frac{|\langle y, u_n \rangle|^2}{s_n^2} < \infty.$$

In that case the solutions are exactly

$$x = x_0 + \sum_{n \in I} \frac{\langle y, u_n \rangle}{s_n}\, v_n, \qquad x_0 \in \ker A,$$

and the solution of least norm is $x^\dagger = \sum_{n \in I} s_n^{-1} \langle y, u_n \rangle\, v_n$, the one orthogonal to $\ker A$.

**Proof.** If $A x = y$, then $y$ lies in the range, so $y = P y$, and $\langle y, u_n \rangle = \langle x, A^* u_n \rangle = s_n \langle x, v_n \rangle$, whence $\sum_n s_n^{-2} |\langle y, u_n \rangle|^2 = \sum_n |\langle x, v_n \rangle|^2 \le \|x\|^2$ by Bessel's inequality. Conversely, under the two conditions the series for $x^\dagger$ converges, $A x^\dagger = \sum_n \langle y, u_n \rangle u_n = P y = y$ because $(u_n)$ is an orthonormal basis of the closure of the range, and the solutions differ from $x^\dagger$ by elements of $\ker A$; $x^\dagger$ lies in $(\ker A)^\perp$, the closed span of $(v_n)$, so it has least norm.

So the data's singular coefficients $\langle y, u_n \rangle$ must decay faster than the singular values. When the range of $A$ is infinite-dimensional, $s_n \to 0$ and the map $y \mapsto x^\dagger$ on the range is unbounded: $A v_n = s_n u_n$ has norm $s_n \to 0$ while $\|v_n\| = 1$. A perturbation of size $\delta$ along $u_n$ changes $x^\dagger$ by $\delta / s_n$. For an integer $k \ge 1$, the *truncated singular value expansion* is $x_k = \sum_{n \in I,\ n \le k} s_n^{-1} \langle y, u_n \rangle v_n$, the least-norm solution of $A x = P_k y$ with $P_k$ the projection onto $\operatorname{span}\{u_n : n \in I,\ n \le k\}$, a bounded regularization of the inverse.

## Depends on

- [Singular value expansion of a compact operator](singular-value-expansion-of-a-compact-operator.md)

## Proof depends on

- [Singular value expansion of a compact operator](singular-value-expansion-of-a-compact-operator.md)

## Sources

- C. Clason, *Regularization of Inverse Problems*, lecture notes, arXiv:2001.00617v2 (8 February 2021), <https://arxiv.org/abs/2001.00617v2>: §3.1, Definition 3.2, Lemma 3.4 and Theorem 3.5 (least-squares solutions $x^\dagger+\ker A$, with the unique minimum-norm solution in $(\ker A)^\perp$); Corollary 3.8 (the minimum-norm solution operator is unbounded for compact operators of infinite rank); §3.2, Theorem 3.10 with its proof, the Picard condition (3.13), the minimum-norm series (3.14), and the following discussion of noise amplification by $\delta/s_n$ (pp. 23–24). The notes work over real Hilbert spaces (§§1.1 and 2.1).

- B. Jin, *Computational Inverse Problems*, lecture slides, Chinese University of Hong Kong, autumn 2024, Lecture 2, <https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect2.pdf>: slide 5 (Review: solvability condition, Picard's criterion 1909: solvability iff $y = Py$ and $\sum_n s_n^{-2} |(y, u_n)|^2 < \infty$, and the form of all solutions) and slides 6–7 (truncated singular value decomposition as the least-norm solution of $Ax = P_k y$).
