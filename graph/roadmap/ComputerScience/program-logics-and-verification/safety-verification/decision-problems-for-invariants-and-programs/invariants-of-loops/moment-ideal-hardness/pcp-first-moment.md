# The first moment that detects a PCP solution

Let $P$ consist of $N \ge 1$ distinct pairs of words over a finite alphabet, excluding the
pair of two empty words. Take the guarded affine loop for $P$, with a
concatenation-preserving binary encoding whose integer values distinguish all words.
A solution of the Post correspondence problem (PCP) for $P$ is a nonempty sequence of
pairs from $P$, with repetition allowed, giving the same concatenation on both sides.

Fix an integer $\ell \ge 1$. Write $t_n$ for the value of the loop variable $t$ after $n$
transitions, counting the initialization as the first. Let $\mathbb I^{\le \ell}$ be the
loop's moment invariant ideal of order $\ell$. The formal variable $\mathbb E[t]$ in its
polynomial ring takes the value $\mathbb E[t_n]$ at time $n$.

- If $P$ has no solution, $t_n=0$ with probability one for every integer $n\ge 0$, and
  $\mathbb E[t]\in\mathbb I^{\le \ell}$.
- If $P$ has a solution of length $K\ge 1$, then $\mathbb E[t_{K+2}]\ge N^{-K}>0$ and
  $\mathbb E[t]\notin\mathbb I^{\le \ell}$.

## Depends on

- [PCP solution](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [Guarded affine loop for a Post correspondence instance](pcp-loop.md)
- [Moment invariant ideal of a probabilistic loop](../moment-invariant-ideal.md)

## Proof depends on

- [An injective word homomorphism preserves and reflects PCP solvability](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-map-iff.md)

## Sources

- Julian Müllner, Marcel Moosbrugger and Laura Kovács, [*Strong Invariants Are Hard: On the Hardness of Strongest Polynomial Invariants for (Probabilistic) Programs*](https://arxiv.org/abs/2307.10902v2), arXiv:2307.10902v2 (2023), §5.1, Definitions 5.1 and 5.2, p. 18, and §5.3, the two cases below Figure 3 in the proof of Theorem 5.8, p. 22. Published in [*Proceedings of the ACM on Programming Languages* 8 (POPL), 882–910 (2024)](https://doi.org/10.1145/3632872).
