# Arzelà–Ascoli for curves on a compact interval

Let $I$ be a compact real interval and $g_j:I\to\mathbb R^n$ a sequence of continuous maps. Suppose a single finite bound holds for all $\|g_j(t)\|$, with $j\in\mathbb N$ and $t\in I$. Suppose also that for each $\varepsilon>0$ there is a $d>0$ such that

$$
s,t\in I,\quad |s-t|<d \quad\Longrightarrow\quad
\|g_j(s)-g_j(t)\|\le\varepsilon\quad\text{for every }j.
$$

There are indices $j_1<j_2<\cdots$ and a continuous $g:I\to\mathbb R^n$ such that $g_{j_k}$ converges uniformly to $g$ on $I$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [A family of functions with a common Lipschitz constant is uniformly equicontinuous](../../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/lipschitz-family-is-uniformly-equicontinuous.md) — the meaning of uniform equicontinuity.
- [Uniform limits of continuous functions are continuous](../../../../../Topology/uniform-spaces/uniform-limit-theorem.md) — the meaning of uniform convergence.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Sequences in a compact set have convergent subsequences](../../../../../Topology/topological-spaces/tendsto-subseq.md)
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md)

## Expansion

Attach the countable dense set and diagonal subsequence argument and the completeness of $C(I,\mathbb R^n)$ in the supremum norm used in Teschl, §2.7, proof of Theorem 2.18, p. 55.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140 (2012), author's preliminary version, §2.7, Theorem 2.18 and (2.70), p. 55.

## Related topics

- [Arzelà–Ascoli in C([0,1])](../../../../../Probability/convergence-of-measures/tightness-in-c-0-1-from-a-modulus-of-continuity/is-compact-closure-of-bounded-equicontin.md) — the compact-closure form for scalar functions on the unit interval.
