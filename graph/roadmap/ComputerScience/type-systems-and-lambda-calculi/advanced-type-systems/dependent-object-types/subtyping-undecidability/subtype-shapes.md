# Shapes of subtypes in invertible D<: contexts

Let $\Gamma$ be a well-formed invertible context of $D_{<:}$. For types in scope in the displayed subtyping judgments, the following shape restrictions hold:

1. If $\Gamma\vdash T<:\bot$, then $T=\bot$.
2. If $\Gamma\vdash T<:\{A:S..U\}$, then $T=\bot$ or $T$ is a declaration $\{A:S'..U'\}$ for some $S',U'$.
3. If $\Gamma\vdash T<:\forall(x:S)\,U$, then $T=\bot$, or $T=y.A$ for a variable $y$ in $\Gamma$, or $T$ is a dependent function $\forall(x:S')\,U'$ for some $S',U'$.

Type shapes are syntactic, up to renaming bound variables.

## Depends on

- [The calculus D<:](../the-calculus-d-sub.md)
- [Invertible contexts](invertible-contexts.md)

## Proof depends on

- [Selection by context lookup](selection-by-context-lookup.md)

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §4.4, Lemma 8, p. 9:8.
