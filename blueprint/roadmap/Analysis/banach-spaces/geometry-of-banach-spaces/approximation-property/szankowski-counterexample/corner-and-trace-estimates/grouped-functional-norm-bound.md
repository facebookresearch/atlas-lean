---
declaration: theorem
---

# The grouped functional norm bound

For $m>n\ge2$, each grouped stage functional has norm at most $Q_n^{-3}q_{n+1}^{-2}\sqrt{q_n}$. Its full-dual ultralimit functional has the same bound.

## Proof sketch

The matching current block has projective matrix norm $\sqrt{q_n}$. The tail partial isometry has at most $(Q_m/(Q_nq_{n+1}))^2$ nonzero unit columns, so the column bound gives that presentation cost. Tensor the finite presentations, whose Euclidean vector norms multiply, include the scalar $Q_n^{-1}$, and divide by $|D_m|=Q_m^2$ in the trace functional. The cofinite ultrafilter removes the earlier stages; all stage sums are uniformly bounded by the finite number of summands.

## Depends on

- [Finite matrices representing the grouped sums](grouped-finite-corner-matrices.md)

## Proof depends on

- [The late-stage corner tensor normal form](late-stage-corner-normal-form.md)
- [Norm of orthogonal Hilbert block amplifications](orthogonal-tail-block-norms.md)
- [Matching and cross-partition Hadamard block estimates](../hadamard-and-partition-data/hadamard-matching-cross-block-estimates.md)
- [Finite trace matrices paired with a tail functional](../matrix-and-hilbert-foundations/finite-trace-tail-functional.md)
- [Ultralimit functionals on the diagonal lift](../matrix-and-hilbert-foundations/ultralimit-diagonal-functional.md)
- [The column bound for the finite projective matrix norm](../matrix-and-hilbert-foundations/matrix-column-nuclear-bound.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Lemma3,(3.2), original scan printed p98; proof pp101–103.
