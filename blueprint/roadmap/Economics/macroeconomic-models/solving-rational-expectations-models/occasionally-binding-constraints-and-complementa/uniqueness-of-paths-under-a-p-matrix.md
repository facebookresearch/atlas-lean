# Uniqueness of paths under a P-matrix

In the [otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md), assume
Assumptions 1–3, with shocks for finitely many periods stacked into the initial condition. Fix $T \ge 1$ and let $M$ be the matrix of
Definition 1 there. Call a convergent path $(x_t)_{t\ge1}$ a *$T$-path* if it satisfies the model's equations in periods $1, \dots, T$, and from period $T + 1$ on
satisfies them with the max removed, $x_{1,t} = f_t$.

1. If $M$ is a P-matrix, then for any initial condition there is a unique $T$-path.
2. If $M$ is a P-matrix and $(x_t)$ is a solution to the model with the bound with $x_{1,t} > 0$ for $t > T$, then $(x_t)$ is the unique solution with
    $x_{1,t} > 0$ for $t > T$.

3. If the model's sequential radius is at least $T$ and $M$ is not a P-matrix, there are an initial state and shocks, with finitely many nonzero
    elements, for which there are several $T$-paths.

*Proof.*

- *$T$-paths and the LCP.* Let $q$ be as in Definition 1 for the given initial condition. If $y$ solves the LCP $(q, M)$, the solution of the problem with
    news for $y$ is a $T$-path: for $t \le T$, $x_{1,t} = (q + My)_t$, $y_t \ge 0$ and $y_tx_{1,t} = 0$ give $x_{1,t} = \max\{0, f_t\}$, as in the proof of
    [occasionally binding constraints as linear complementarity problems](occasionally-binding-constraints-as-linear-complementarity-problems.md),
    part 1; and for $t > T$, $x_{1,t} = f_t$. Conversely, a $T$-path solves the problem with news for $y_t = x_{1,t} - f_t$, $t \le T$, and this $y$ solves the
    LCP $(q, M)$ by the same argument. Since a solution of the problem with news determines its forcing path, $T$-paths and solutions of the LCP
    $(q, M)$ correspond one to one.

- *Part 1.* By [P-matrices give unique complementarity solutions](p-matrices-give-unique-complementarity-solutions.md), the LCP $(q, M)$ has a unique
    solution, so there is a unique $T$-path.

- *Part 2.* For $t > T$, $x_{1,t} = \max\{0, f_t\} > 0$ forces $x_{1,t} = f_t$, so $(x_t)$ is a $T$-path, and so is every solution with $x_{1,t} > 0$ for $t > T$.
    Part 1 gives uniqueness.

- *Part 3.* By the same page, there is $q^*$ for which the LCP $(q^*, M)$ has two solutions. Since $[Q_x, Q_1, \dots, Q_S]$ has rank $T$, there are $\hat x_0$ and
    $\varepsilon_1, \dots, \varepsilon_S$, with $\varepsilon_t = 0$ for $t > S$, giving $q = q^*$. The two solutions give two $T$-paths. $\square$

The source states this as Corollary 1 of the main text, obtained by applying its Theorem 2 to the model through its Theorem 1, with the
sequential radius of its Definition 3 for part 3. There, part 2 is noted as implied by part 1. Here $T \ge 1$, and shocks are present for finitely
many periods, as in the source's Appendix D.1.

## Depends on

- [Otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md)
- [P-matrices give unique complementarity solutions](p-matrices-give-unique-complementarity-solutions.md)

## Proof depends on

- [Occasionally binding constraints as linear complementarity problems](occasionally-binding-constraints-as-linear-complementarity-problems.md)

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Corollary 1 (manuscript pp.19–20), with Definition 3 (manuscript p.17), and from the author-hosted online appendix accompanying it, Appendix D.1–D.2 (appendix pp.17–22).
