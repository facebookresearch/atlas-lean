# Uniqueness in purely backward-looking models

In the [otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md), assume
Assumptions 1–3 for the stacked system, and suppose the model is *purely backward-looking*: it has no future-dated terms, $\hat C = 0$. Consider
shocks with $\varepsilon_t = 0$ for $t > S$, for some $S$.

1. *Shape of $M$.* For every $T \ge 1$, $M$ is lower triangular with every diagonal entry equal to $M_{1,1}$.
2. *Corollary 8, part 1.* If $M_{1,1} > 0$, then for any initial state and such shocks there is at most one path that satisfies the model's equations
    and eventually escapes the bound.
3. *Corollary 8, part 2.* Suppose $M_{1,1} \le 0$, and that some shock component $j$ moves the bounded variable in the period it occurs: in the notation of
    Definition 3 there, the entry of $Q_t$ in row $t$ and column $j$ is nonzero for every $t$. Then for every $T \ge 1$ there are an initial state and
    shocks with $\varepsilon_t = 0$ for $t > T$ for which there are several paths that satisfy the model's equations in periods $1, \dots, T$ and, from period $T + 1$ on,
    satisfy them with the max removed.

The source states Corollary 8 in its online Appendix E.4 for arbitrary shock paths; here the shocks vanish after finitely many periods, as the
stacking requires. The shape of $M$ is noted in its Section 4.2. The source states part 2 of Corollary 8 under the assumption that some dated shock has a nonzero
impact on the bounded variable, without a printed proof; part 3 here reads that assumption as a nonzero contemporaneous effect in every period. Existence of an escaping path is not claimed, as the source's footnote on this result notes.

## Depends on

- [Otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md)

## Proof depends on

- [Linear complementarity problem](linear-complementarity-problem.md)
- [Uniqueness of paths under a P-matrix](uniqueness-of-paths-under-a-p-matrix.md)

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author's accepted manuscript, Section 4.2 (manuscript pp.20–21), and from the author-hosted online appendix accompanying it, Appendix E.4, Corollary 8 and its footnote (appendix p.45).
