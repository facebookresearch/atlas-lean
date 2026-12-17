# Points with finitely many forward visits have a last visit

Let $T:X\to X$ be a bijection such that $T$ and its inverse are measurable on a measure space $(X,\mathcal A,\mu)$, and assume $\mu(T^{-1}(B))=\mu(B)$ for all $B\in\mathcal A$. Fix $A\in\mathcal A$ and write $E_A=\{x\in A:T^n(x)\notin A\text{ for every integer }n\ge1\}$. Then

$$
\{x\in A:\{n\in\mathbb Z:n\ge1,\ T^n(x)\in A\}\text{ is finite}\}
= A\cap\bigcup_{k=0}^{\infty}T^{-k}(E_A).
$$

Here $T^k$ denotes $k$ iterations for nonnegative integers $k$, with $T^0$ the identity, and $T^{-k}(E_A)$ means the preimage of $E_A$ under $T^k$.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

None.

## Sources

- Frédéric Paulin, “Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables,” Université Paris-Saclay M2 lecture notes, preliminary 2026–27 version, §1.1, equations (7)–(9), pp. 31–32.
