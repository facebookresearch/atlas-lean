# Almost multilinear matroids

A finite matroid is almost multilinear over a field when, to any positive accuracy, all its ranks are approximated by the dimensions of sums of subspaces divided by a common positive integer.

Let $K$ be a [field](../../../Algebra/rings-and-fields/field.md) and let $M$ be a finite [matroid](matroids-given-by-rank-functions.md) with ground set $E$ and rank function $r$ (in Mathlib, a `Matroid` with `Matroid.Finite`, and $r$ given by `Matroid.eRk`). Then $M$ is *almost multilinear over $K$* if for every $\varepsilon > 0$ there are a finite-dimensional vector space $V$ over $K$, an integer $c \ge 1$ and subspaces $W_e \subseteq V$ for $e \in E$ such that

$$
\Big| r(S) - \frac{1}{c} \dim \sum_{e \in S} W_e \Big| < \varepsilon \qquad \text{for every } S \subseteq E .
$$

Since $E$ is finite, these strict inequalities for every $S$ are the same as a strict bound $\max_{S \subseteq E} \big| r(S) - \dim \sum_{e \in S} W_e / c \big| < \varepsilon$ on the largest error.

## Sources

- L. Kühne and G. Yashfe, "On entropic and almost multilinear representability of matroids", *Duke Mathematical Journal* 175 (2026), no. 8, 1363–1451, doi:10.1215/00127094-2025-0047; read as arXiv:2206.03465v3, <https://arxiv.org/abs/2206.03465v3>: Problem 1.3, Definition 2.4 and the definition of almost multilinear matroids that follows it, and the definition of polymatroids after Definition 2.1, of arXiv:2206.03465v3.
