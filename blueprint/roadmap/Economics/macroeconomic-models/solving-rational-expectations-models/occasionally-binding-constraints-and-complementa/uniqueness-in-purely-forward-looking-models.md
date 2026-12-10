# Uniqueness in purely forward-looking models

In the [otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md), assume
Assumptions 1–3 for the stacked system, and suppose the model is *purely forward-looking*: it has no lagged endogenous terms, $\hat A = 0$.
Let $M_{1,1}$ be the first entry of the matrix $M$ of Definition 1 there, and $Q_1$ the matrix of Definition 3 for $T = 1$.

1. Suppose the shocks satisfy $\varepsilon_t = 0$ for $t > S$, for some $S$. If $M_{1,1} > 0$, then for any initial state the model with the bound has exactly
    one solution, and it eventually escapes the bound.

2. Suppose $Q_1 \ne 0$. If $M_{1,1} \le 0$, then for any initial state $\hat x_0$ there is $\varepsilon_1$, with $\varepsilon_t = 0$ for $t > 1$, for which the model with the bound has
    two solutions that eventually escape the bound.

The source states this as Corollary 2 of the main text, after observing in Section 4.2 that for purely forward-looking models $M$ is upper
triangular with a constant diagonal, and argues existence in its footnote 8. Here part 1 is stated for shocks that vanish after finitely many
periods; the source allows $\varepsilon_t \to 0$, and that case is not stated here. The condition $Q_1 \ne 0$ is this page's reading of the source's
hypothesis that the model has "at least one $t$-dated shock with a non-zero impact on $i_t$". The source's remark that, with a shock to the bounded
equation, $M_{1,1} \ne 0$ suffices for this is not stated here.

## Depends on

- [Otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md)
- [Uniqueness of paths under a P-matrix](uniqueness-of-paths-under-a-p-matrix.md)

## Proof depends on

- [P-matrices give unique complementarity solutions](p-matrices-give-unique-complementarity-solutions.md)
- [Occasionally binding constraints as linear complementarity problems](occasionally-binding-constraints-as-linear-complementarity-problems.md)

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Section 4.2 (manuscript p.20) and Corollary 2 with footnote 8 (manuscript pp.20–21), and from the author-hosted online appendix accompanying it, Appendix D.2 (appendix p.20).
