# Arzelà–Ascoli for curves on a compact interval

Let $I$ be a compact real interval, $n$ a natural number and $(g_j)_{j\in\mathbb N}$ a sequence of continuous maps from $I$ to Euclidean space $\mathbb R^n$. Assume there is a real number $M$ such that $\|g_j(t)\|\le M$ for every $t\in I$ and every $j$. Assume also that for each $\varepsilon>0$ one can choose $\delta>0$ such that

$$
s,t\in I,\quad |s-t|<\delta \quad\Longrightarrow\quad
\|g_j(s)-g_j(t)\|\le\varepsilon\quad\text{for all }j.
$$

Then there are a strictly increasing map $\varphi:\mathbb N\to\mathbb N$ and a continuous map $g:I\to\mathbb R^n$ such that $g_{\varphi(k)}$ converges uniformly to $g$. That is, for every $\varepsilon>0$ there is an $N\in\mathbb N$ such that $\|g_{\varphi(k)}(t)-g(t)\|<\varepsilon$ for all $k\ge N$ and $t\in I$. No positive length is required of the interval.

## Depends on

- [Euclidean space](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md)

## Proof depends on

- [Countable dense subsets of compact sets](countable-dense-subsets-of-compact-sets.md)
- [A uniformly Cauchy diagonal subsequence of curves](uniformly-cauchy-diagonal-subsequence.md)
- [Supremum norm of a continuous map on a compact space](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/supremum-norm.md)
- [Pointwise bounds for the uniform distance](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/pointwise-distance-bound.md)
- [Completeness of continuous maps for compact convergence](complete-continuous-maps-for-compact-convergence.md)
- [Uniform convergence on a compact domain](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/uniform-and-function-space-convergence.md)

## Sources

- A. Freire, [*Ascoli-Arzela Theorem-notes*](https://web.math.utk.edu/~afreire/teaching/m447f16/AscoliArzelaNotes.pdf#page=2), University of Tennessee, Knoxville, Math 447, version of 10 October 2017, definition (i) on p. 1, the corollary for $\mathbb R^n$ on p. 2 and the proof on p. 4. The compact metric domain here is $I$; the single bound and common modulus supply the corollary's pointwise bounds and equicontinuity.
- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=66), author's preliminary version, §2.7, Theorem 2.18, (2.70) and proof, p. 55; §2.1, (2.2)–(2.6), p. 34, for the curve and norm notation. [Published edition](https://doi.org/10.1090/gsm/140), AMS, Graduate Studies in Mathematics 140 (2012) (not read; unverified).

## Related topics

- [Arzelà–Ascoli in C([0,1])](../../../../../Probability/convergence-of-measures/tightness-in-c-0-1-from-a-modulus-of-continuity/is-compact-closure-of-bounded-equicontin.md), the compact-closure form for scalar functions on the unit interval.
