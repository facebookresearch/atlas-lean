# P-matrices give unique complementarity solutions

Let $T \ge 1$ and $M \in \mathbb{R}^{T\times T}$. The [linear complementarity problem](linear-complementarity-problem.md) $(q, M)$ has a unique solution for
every $q \in \mathbb{R}^T$ if and only if $M$ is a P-matrix. If $M$ is not a P-matrix, then for some $q$ the LCP $(q, M)$ has multiple solutions.

Here a P-matrix is as on the linked page: for every $z \ne 0$ there is $t$ with $z_t(Mz)_t > 0$.

*Proof.*

*Step 1: at most one solution.* Let $M$ be a P-matrix and let $y$, $\tilde y$ solve the LCP $(q, M)$. For each $t$,

$$(y - \tilde y)_t\bigl(M(y - \tilde y)\bigr)_t = y_t(q + My)_t + \tilde y_t(q + M\tilde y)_t - y_t(q + M\tilde y)_t - \tilde y_t(q + My)_t \le 0,$$

since the first two terms vanish and the last two are products of nonnegative numbers. So $z = y - \tilde y$ has $z_t(Mz)_t \le 0$ for all $t$, and $z = 0$.

*Step 2: multiplicity when $M$ is not a P-matrix.* Take $z \ne 0$ with $z_t(Mz)_t \le 0$ for all $t$, and put $y = \max\{z, 0\}$ and $\tilde y = \max\{-z, 0\}$
entrywise, so $z = y - \tilde y$ and $y \ne \tilde y$. Choose $a, b \in \mathbb{R}^T$ entrywise:

- if $z_t > 0$: $a_t = 0$ and $b_t = -(Mz)_t$, which is $\ge 0$ because $z_t(Mz)_t \le 0$;
- if $z_t < 0$: $a_t = (Mz)_t \ge 0$ and $b_t = 0$;
- if $z_t = 0$: $a_t = \max\{(Mz)_t, 0\}$ and $b_t = \max\{-(Mz)_t, 0\}$.

Then $a, b \ge 0$, $a - b = Mz$, $a_ty_t = 0$ and $b_t\tilde y_t = 0$. With $q = a - My$ we get $q + My = a$ and $q + M\tilde y = a - Mz = b$, so $y$ and
$\tilde y$ are two solutions of the LCP $(q, M)$. In particular, if every LCP $(q, M)$ has a unique solution, $M$ is a P-matrix.

*Step 3: existence when $M$ is a P-matrix,* by induction on $T$.

- *Principal submatrices.* Every principal submatrix of a P-matrix is a P-matrix: extend a vector by zeros outside the chosen indices.
- *Scaling.* If $u$ solves the LCP $(p, M)$ and $s > 0$, then $u/s$ solves the LCP $(p/s, M)$.
- *Case $T = 1$.* $M = (m)$ with $m > 0$, and $y = \max\{0, -q/m\}$ solves the LCP.
- *Continuity.* Suppose every LCP $(p, M')$ of order $T - 1$ has a unique solution $u(p)$, for a P-matrix $M'$. If $p_k \to p$, the $u(p_k)$ are
    bounded: otherwise $u(p_k)/\lVert u(p_k)\rVert$ has a limit $\zeta$ with $\lVert\zeta\rVert = 1$ that solves the LCP $(0, M')$, as does $0$, against step 1.
    Every limit point of $u(p_k)$ solves the LCP $(p, M')$, because the conditions are closed, so it equals $u(p)$. Hence $u$ is continuous.

- *Inductive step.* Let $T \ge 2$ and write

    $$M = \begin{pmatrix} m & r'\\ c & M'\end{pmatrix},\qquad q = \begin{pmatrix} q_1\\ p\end{pmatrix},$$

    with $M'$ the principal submatrix on the indices $2, \dots, T$. By the induction hypothesis and step 1, $u(t) = u(p + tc)$ is the unique solution
    of the LCP $(p + tc, M')$ for $t \ge 0$, continuous in $t$. Put $y(t) = (t, u(t))$ and $\varphi(t) = q_1 + mt + r'u(t)$. Then $y(t) \ge 0$, and
    the conditions of the LCP $(q, M)$ in the indices $2, \dots, T$ hold, because $(q + My(t))_{2:T} = p + tc + M'u(t)$. It remains to find $t \ge 0$ with
    $\varphi(t) \ge 0$ and $t\varphi(t) = 0$. If $\varphi(0) \ge 0$, take $t = 0$.

- *Growth of $\varphi$.* Suppose $\varphi(t_k) \le 0$ along $t_k \to \infty$. By scaling, $u(t_k)/t_k = u(p/t_k + c) \to u(c)$, so
    $\varphi(t_k)/t_k \to m + r'u(c) \le 0$. Then $\hat z = (1, u(c)) \ne 0$ has $\hat z_1(M\hat z)_1 = m + r'u(c) \le 0$, and, for $i \ge 2$,
    $\hat z_i(M\hat z)_i = u(c)_i\bigl(c + M'u(c)\bigr)_i = 0$, because $u(c)$ solves the LCP $(c, M')$. This contradicts that $M$ is a P-matrix. So
    $\varphi(\bar t) > 0$ for some $\bar t > 0$. If $\varphi(0) < 0$, the [intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md) gives $t \in (0, \bar t)$ with $\varphi(t) = 0$, and
    $y(t)$ solves the LCP $(q, M)$.

Steps 1 and 3 give a unique solution for every $q$ when $M$ is a P-matrix; step 2 gives the converse and the last claim. $\square$

The source states this as Theorem 2 of the main text, citing Samelson, Thrall and Wesler (1958) and Cottle, Pang and Stone, and gives the
argument of step 1 after it. The statement is also obtained by combining that argument with Murty's Theorems 3.12–3.14 for P-matrices defined by
positive principal minors: step 1 and Murty's Theorem 3.14 make such an $M$ have positive principal minors, so Theorem 3.13 gives a unique
solution for every $q$; conversely, Theorems 3.14 and 3.12 give the P-matrix property from uniqueness, and the contrapositive of Theorem 3.14
gives multiple solutions for some $q$. The proof above is this page's own and works with the sign form directly.

## Depends on

- [Linear complementarity problem](linear-complementarity-problem.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Definition 4 (manuscript p.18) and Theorem 2 with the argument after it (manuscript p.19).
- K. G. Murty, *Linear Complementarity, Linear and Nonlinear Programming*, Internet Edition, 1997: Chapter 1, definition of P-matrices (p.18); Chapter 3, Section 3.3, Theorems 3.12 and 3.13 (p.210), Theorem 3.14 (p.211) and Theorem 3.15 (p.212).
