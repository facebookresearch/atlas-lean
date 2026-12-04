# Uniqueness in purely forward-looking models

In the [otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md), assume
Assumptions 1–3 for the stacked system, and suppose the model is *purely forward-looking*: it has no lagged endogenous terms, $\hat A = 0$.
Let $M_{1,1}$ be the first entry of the matrix $M$ of Definition 1 there, and $Q_1$ the matrix of Definition 3 for $T = 1$.

1. Suppose the shocks satisfy $\varepsilon_t = 0$ for $t > S$, for some $S$. If $M_{1,1} > 0$, then for any initial state the model with the bound has exactly
    one solution, and it eventually escapes the bound.

2. Suppose $Q_1 \ne 0$. If $M_{1,1} \le 0$, then for any initial state $\hat x_0$ there is $\varepsilon_1$, with $\varepsilon_t = 0$ for $t > 1$, for which the model with the bound has
    two solutions that eventually escape the bound.

*Proof.*

- *(a) Shape of $M$.* The stacked matrix $A$ has zero columns on the endogenous block, because $\hat A = 0$, so $F = -(B + CF)^{-1}A$ has zero
    columns there too. Started at $x_0 = \mu$ without shocks, the stacked shock entries stay $0$, so $F(x_{t-1} - \mu) = 0$ and the solution of the problem with
    news is $x_t - \mu = s_t$, with $s_{T+1} = 0$ and

    $$s_t = -(B + CF)^{-1}\bigl(Cs_{t+1} + I_{\cdot,1}y_t\bigr),$$

    the source's recursion. For $y$ the $k$-th unit vector, $s_t = 0$ for $t > k$ and $s_t = G^{k-t}s_k$ for $t \le k$, where $G = -(B + CF)^{-1}C$ and
    $s_k = -(B + CF)^{-1}I_{\cdot,1}$. So $M_{t,k} = 0$ for $t > k$, $M_{t,k}$ depends only on $k - t$, and every diagonal entry equals $M_{1,1}$, for every $T$.

- *(b) P-matrices.* An upper triangular $M$ with diagonal $M_{1,1} > 0$ is a P-matrix: for $z \ne 0$, take the largest $t$ with $z_t \ne 0$; then
    $(Mz)_t = M_{1,1}z_t$ and $z_t(Mz)_t > 0$. If $M_{1,1} \le 0$, then $z$ the first unit vector has $z_t(Mz)_t \le 0$ for all $t$, so $M$ is not a P-matrix.

- *(c) After the last shock.* Let $\varepsilon_t = 0$ for $t > S$ and $T \ge S$. For $t > T$ there is no forcing and the stacked shock entries of $x_{t-1}$ are $0$, so
    $x_t - \mu = F(x_{t-1} - \mu) = 0$ along any $T$-path. Hence $x_{1,t} = f_t = \mu_1 > 0$ for $t > T$, and every $T$-path is a solution to the model with the bound.

- *Part 1.* Fix $T \ge S$. By (a) and (b), $M$ is a P-matrix, so by [uniqueness of paths under a P-matrix](uniqueness-of-paths-under-a-p-matrix.md),
    part 1, there is a unique $T$-path, and by (c) it is a solution with $x_{1,t} > 0$ for $t > T$. Any solution has $x_{1,t} > 0$ for $t > T'$, for some $T'$, by
    Assumption 3. Taking $T \ge \max\{S, T'\}$, part 2 of the same page shows it equals that solution.

- *Part 2.* Take $T = 1$, so $M = (M_{1,1})$. If $M_{1,1} < 0$ and $q = 1$, both $y = 0$ and $y = -1/M_{1,1}$ solve the LCP $(q, M)$; if $M_{1,1} = 0$ and $q = 0$,
    every $y \ge 0$ does. Since $Q_1 \ne 0$, some $\varepsilon_1$ gives this $q$ from $\hat x_0$. The two solutions of the LCP give two $T$-paths, as on the same
    page, and by (c) with $S = 1$ both are solutions. $\square$

The source states this as Corollary 2 of the main text, after observing in Section 4.2 that for purely forward-looking models $M$ is upper
triangular with a constant diagonal, and argues existence in its footnote 8. Here part 1 is stated for shocks that vanish after finitely many
periods; the source allows $\varepsilon_t \to 0$, and that case is not stated here. The condition $Q_1 \ne 0$ is this page's reading of the source's
hypothesis that the model has "at least one $t$-dated shock with a non-zero impact on $i_t$". The source's remark that, with a shock to the bounded
equation, $M_{1,1} \ne 0$ suffices for this is not stated here. The proof is this page's own; step (a) uses the recursion of the source's Appendix D.2.

## Depends on

- [Otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md)
- [Uniqueness of paths under a P-matrix](uniqueness-of-paths-under-a-p-matrix.md)

## Proof depends on

- [P-matrices give unique complementarity solutions](p-matrices-give-unique-complementarity-solutions.md)
- [Occasionally binding constraints as linear complementarity problems](occasionally-binding-constraints-as-linear-complementarity-problems.md)

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Section 4.2 (manuscript p.20) and Corollary 2 with footnote 8 (manuscript pp.20–21), and from the author-hosted online appendix accompanying it, Appendix D.2 (appendix p.20).
- K. G. Murty, *Linear Complementarity, Linear and Nonlinear Programming*, Internet Edition, 1997: Chapter 1, definition of P-matrices (p.18), and Chapter 3, Theorem 3.12 (p.210), for the triangular case of step (b).
