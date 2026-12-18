# Randomized decision tree depth for element distinctness

Fix a positive integer $k$ and a constant $0<\delta<1/2$. For each positive integer $n$, element distinctness asks, on input $x=(x_1,\ldots,x_n)\in\mathbb{R}^n$, whether $x_i\ne x_j$ for every $1\le i<j\le n$.

A *randomized algebraic decision tree* of degree bound $k$ on $\mathbb{R}^n$ is a collection of algebraic decision trees $T_\alpha$ on $\mathbb{R}^n$, each of whose tests is a polynomial of degree at most $k$, with probabilities $p_\alpha\ge 0$ such that $\sum_\alpha p_\alpha=1$; each run uses $T_\alpha$ with probability $p_\alpha$. It answers the question with error at most $\delta$ if on every input its answer is correct with probability at least $1-\delta$. Its depth is the maximum of the heights of the $T_\alpha$, not their expected height. Any randomized algebraic decision tree of degree bound $k$ answering this question with error at most $\delta$ has depth $\Omega(n\log n)$ as $n$ grows.

## Depends on

- [Algebraic decision tree](../../convex-hull-algorithms/algebraic-decision-tree.md): the polynomial sign tests of degree at most $k$.

## Proof depends on

- The lower bound from the number of faces of a union of hyperplanes, applied to the hyperplanes $x_i=x_j$ for $1\le i<j\le n$, and closure under complement (Grigoriev, Karpinski, Meyer auf der Heide and Smolensky, STOC 1996, §§2 and 4 (not read; unverified)).

## Sources

- D. Grigoriev, [*Randomized Complexity Lower Bound for Arrangements and Polyhedra*](https://doi.org/10.1007/PL00009425), *Discrete & Computational Geometry* 21 (1999), 329–344, introduction, p. 330, discussion of [12] for fixed-degree tests, and §3, p. 338, for the probabilities, the error probability and depth as the maximum (stated there for randomized computation trees), in the [Springer PDF](https://link.springer.com/content/pdf/10.1007/PL00009425.pdf).
- D. Grigoriev, M. Karpinski, F. Meyer auf der Heide and R. Smolensky, [*A Lower Bound for Randomized Algebraic Decision Trees*](https://theory.cs.uni-bonn.de/marek/publications/stoc96.pdf), STOC 1996, 612–619, §2 and §4, Main Theorem and Main Corollary (b) (not read; unverified).
- D. Grigoriev, M. Karpinski, F. Meyer auf der Heide and R. Smolensky, [*A lower bound for randomized algebraic decision trees*](https://doi.org/10.1007/BF01270387), *Computational Complexity* 6 (1996), 357–375, abstract.
