# A Seidel-type algorithm for violator spaces

Let $(H, \mathrm{cl})$ be a violator space with $n$ constraints and combinatorial dimension $\delta$, accessed through a *violation test* (for every finite subset $B\subseteq H$ and every $f\in H$, does $f$ violate $B$?) and a *basis computation* on sets of at most $\delta(\delta + 1)$ constraints. The algorithm solveVS, a variant of Seidel's randomized incremental algorithm, inserts the constraints in a uniformly random order; every basis computation of a call includes its set $W$ of witness constraints, and when the $i$-th constraint $f_i$ violates the current basis $B_{i-1}$, the call recurses on $f_1, \dots, f_i$ with the witness set $W \cup B_{i-1} \cup \{f_i\}$, so that the recursion depth is at most $\delta$. With correct oracles, the true dimension $\delta$, fuel $\delta+1$, a repetition-free enumeration of $H$ and $W=\emptyset$, it returns a basis of $H$ without failure. For $\delta\ge1$ and $n\ge1$ it makes an expected $O(\delta^{\delta + 1} n)$ violation tests and an expected $O(1 + (\delta \ln n)^\delta)$ basis computations. For $\delta = 0$ every basis is empty and no constraint violates it, so it makes exactly $n$ violation tests and one basis computation. For $n\ge1$, fixed dimension and fixed prices, the expected charged work is $O(n)$: it counts the price per test times the number of tests plus the price per basis call times the number of basis calls. This does not bound arbitrary implementation overhead.

## Expansion

Statement prerequisites:

- [Violator space](violator-space.md)
- [Uniformly random rearrangement of a list](../../randomized-algorithms/average-case-running-time/uniform-permutation.md)

## Sources

- S. Har-Peled, *Geometric Approximation Algorithms*, revised online chapter "Linear programming in low dimensions" (Chapter 22), <https://sarielhp.org/book/chapters/lp.pdf>: Section 22.6.2.1 (solveVS, "a variant of Seidel's algorithm", Figure 22.5), Lemma 22.6.8 (recursion depth at most $\delta$) and Theorem 22.6.9 (its expected numbers of violation tests and basis computations); Section 22.7 treats Clarkson's algorithm for violator spaces separately
