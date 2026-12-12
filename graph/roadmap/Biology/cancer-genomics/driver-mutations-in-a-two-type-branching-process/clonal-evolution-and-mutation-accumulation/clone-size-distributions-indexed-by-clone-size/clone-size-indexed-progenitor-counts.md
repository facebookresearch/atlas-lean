# Clone-size-indexed progenitor counts

**Homeostatic clones.** Let $a, b, c \ge 0$ with $a + b + c = 1$. A progenitor cell (P) divides into two progenitors (PP), a progenitor and a differentiated cell (PD) or two differentiated cells (DD) with probabilities $a$, $b$, $c$, where D cells are differentiated and never divide. Index the process by the clone size $n$ (each division adds one cell) rather than by time; then, starting from one progenitor, the number $k$ of progenitors performs a lattice walk with up, flat and down steps of probabilities $a$, $b$, $c$, stopped when it reaches $0$, when the clone stops growing (gambler's ruin). Let $P_{n,k}$ be the probability that the clone reaches $n$ cells and has $k$ progenitors when it has $n$ cells, with $P_{0,k} = 0$.

**Theorem.** For every $n \ge 0$ and every $k \ge 1$,

$$
P_{n,k} = \sum_{i=0}^{\lfloor (n-k)/2\rfloor}\binom{n-1}{k+2i-1}\Big(\binom{k+2i-1}{i} - \binom{k+2i-1}{i-1}\Big)a^{k+i-1}b^{n-k-2i}c^i ,
$$

where $\binom{m}{-1} = 0$, $0^0 = 1$, and the sum is empty when $n < k$.

## Remarks

The source's other results on this model, and its exact Luria-Delbrück law for a growing clone with mutations, are stated on pages of their own:

- [the probability $P_{n,0}$ of a fully differentiated clone as a weighted Motzkin number](../../progenitor-prob-zero-eq-sum.md) (Corollary 2.1);
- [the bivariate generating function $F(x,t) = \sum_{n,k} P_{n,k} x^k t^n$](../../has-sum-bivariate-gen-fun.md) (Theorem 2.2);
- for $a > 0$, [the generating function $G(t) = \sum_n P_{n,0} t^n$](../../has-sum-absorption-gen-fun.md) and [its value $G(1) = \min\{a, c\}/a$](../../has-sum-absorption-prob.md) (Corollary 2.2);
- for $a = 0$, [$P_{n,0} = b^{n-2}c$ for $n \ge 2$](../../progenitor-prob-zero-of-a-eq-zero.md), [$G(t) = ct^2/(1-bt)$ for $|bt| < 1$](../../has-sum-absorption-gen-fun-of-a-eq-zero.md) and [$G(1) = 1$ when $c > 0$](../../has-sum-absorption-prob-of-a-eq-zero.md), and [$G(1) = 0$ when $b = 1$](../../has-sum-absorption-prob-of-b-eq-one.md);
- the exact Luria-Delbrück recursion for the probability $p^{(k)}_m$ of $m$ mutants among $k$ cells, [its initial value](../../mutant-prob-one.md), [the recursion for $m \ge 1$](../../mutant-prob-eq.md) (Theorem 3.1) and [for $m = 0$](../../mutant-prob-zero-eq.md), and [the mean mutant count](../../mutant-mean-eq.md) (Theorem 3.3).

## Expansion

Because division outcomes do not depend on division times, indexing by clone size removes time entirely: the progenitor count is a Motzkin-type path, and the ballot-type factor $\binom{k+2i-1}{i} - \binom{k+2i-1}{i-1}$ counts paths that stay positive. Clone-size data from lineage tracing can then be fitted without knowing clone ages.

## Sources

- A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99, 20140654, Theorem 2.1, stated there for $k > 1$ (and, for the results in the remarks, Corollaries 2.1–2.2 and Theorems 2.2, 3.1 and 3.3); preprint "An Exact, Time-Independent Approach to Clone Size Distributions in Normal and Mutated Cells", arXiv:1311.5769 (2013), with the same numbering, <https://doi.org/10.48550/arXiv.1311.5769>.
