# Picard criterion for a compact operator

Let $A:H_1\to H_2$ be compact and linear
between real Hilbert spaces, with singular system $(s_i,u_i,v_i)$ indexed by an initial
segment $I$ of the natural numbers (possibly empty or infinite). The positive singular values
are nonincreasing and tend to zero in the infinite case. The left and right vectors form
orthonormal bases of $\overline{\operatorname{ran} A}$ and $(\ker A)^\perp$, respectively,
with $Av_i=s_i u_i$ and $A^*u_i=s_i v_i$. Write $P$ for the orthogonal projection onto
$\overline{\operatorname{ran} A}$ and $b_i(y)=\langle y,u_i\rangle/s_i$.

For $y\in H_2$, the equation $Ax=y$ is solvable exactly when $Py=y$ and
$\sum_{i\in I}|b_i(y)|^2\lt \infty$. In that case $x^\dagger=\sum_{i\in I}b_i(y)v_i$
converges in norm, and the solution set is $x^\dagger+\ker A$. The vector $x^\dagger$ lies
in $(\ker A)^\perp$ and uniquely minimizes the norm among all solutions. Perturbing $y$ by
$\delta u_i$, for $\delta>0$, perturbs this minimizer by $(\delta/s_i)v_i$. If the range
is infinite-dimensional, the map taking exact data to their minimum-norm solutions is unbounded.

For each $k\ge 1$, retaining only the first $k$ terms (all available terms if there are fewer)
gives a bounded linear map of the data. It gives the unique minimum-norm solution for the data
orthogonally projected onto the span of the retained left singular vectors.

## Sources

- C. Clason, [*Regularization of Inverse Problems*](https://arxiv.org/abs/2001.00617v2), 8 February 2021, §3.1, Definition 3.2, Lemma 3.4, Theorem 3.5 and Corollary 3.8; §3.2, Theorem 3.10, (3.13)–(3.14) and the subsequent discussion of noise (pp. 23–24).
- B. Jin, [*Computational Inverse Problems*, Lecture 2](https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect2.pdf), autumn 2024, slide 5 (solvability and the solution set), slides 6–7 (truncation).
