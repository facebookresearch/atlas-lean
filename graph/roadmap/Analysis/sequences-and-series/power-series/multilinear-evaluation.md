# Joint analyticity of multilinear evaluation

Let $I$ be a finite set, and let $F$ and the spaces $E_i$ for $i\in I$ be normed spaces over a nontrivially normed field $\mathbb K$. Write $E=\prod_{i\in I}E_i$ with the supremum norm and let $L$ be the space of continuous $\mathbb K$-multilinear maps from the family $(E_i)_{i\in I}$ to $F$, with the operator norm.

For any subset $S\subseteq L\times E$, the evaluation map

$$
L\times E\longrightarrow F,\qquad (A,v)\longmapsto A(v)
$$

is analytic at every point of $S$ in the ambient product space. When $I$ is empty, $v$ is the empty tuple.

## Sources

- Mathlib, [`ContinuousMultilinearMap.analyticOnNhd_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/CPolynomial.lean#L396-L398).
