# Cotlar–Stein almost-orthogonality lemma

Let $H_1, H_2$ be complex Hilbert spaces and let $(T_j)_{j \in I}$ be a countable family of bounded linear operators $T_j \colon H_1 \to H_2$ satisfying summable pairwise almost-orthogonality bounds. Then the series $\sum_{j \in I} T_j$ converges in the strong operator topology to a bounded operator with norm controlled by the Schur bounds.

**Lemma.** Assume there exist finite constants $A, B \ge 0$ such that

$$
\sup_{j \in I} \sum_{k \in I} \|T_j^* T_k\|^{1/2} \le A, \qquad \sup_{j \in I} \sum_{k \in I} \|T_j T_k^*\|^{1/2} \le B.
$$

Then for every finite subset $F \subseteq I$,

$$
\left\| \sum_{j \in F} T_j \right\|_{H_1 \to H_2} \le \sqrt{AB},
$$

and for every $u \in H_1$ the net of finite partial sums $\sum_{j \in F} T_j u$ converges in $H_2$ to $Tu$ for a unique bounded linear operator $T \colon H_1 \to H_2$ satisfying $\|T\|_{H_1 \to H_2} \le \sqrt{AB}$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Lemma 18.6.5, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Theorem C.5, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
