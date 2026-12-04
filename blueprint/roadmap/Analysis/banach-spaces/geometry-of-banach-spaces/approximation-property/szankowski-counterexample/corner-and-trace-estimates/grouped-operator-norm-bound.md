---
declaration: theorem
---

# The grouped operator norm bound

For every $m$ and $n\ge2$, each grouped stage operator and its diagonal lift have norm at most $Q_n^{-1}q_n^{15/32}$.

## Proof sketch

For $m>n$, use the common late-stage block form and the orthogonal-block norm identity; only $h\ne g$ occurs, so each current block is a cross block. For $m\le n$, the star label differs from $g$, so the same cross estimate applies. The amplification identity handles the outer Hilbert tail and the diagonal norm identity handles all copies.

## Depends on

- [Finite matrices representing the grouped sums](grouped-finite-corner-matrices.md)

## Proof depends on

- [The late-stage corner tensor normal form](late-stage-corner-normal-form.md)
- [The early-stage corner normal form](early-stage-corner-normal-form.md)
- [Norm of orthogonal Hilbert block amplifications](orthogonal-tail-block-norms.md)
- [Matching and cross-partition Hadamard block estimates](../hadamard-and-partition-data/hadamard-matching-cross-block-estimates.md)
- [Diagonal operator lifts and compressions](../matrix-and-hilbert-foundations/diagonal-operator-lift.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Lemma3,(3.3), original scan printed p98; proof pp101–103.
