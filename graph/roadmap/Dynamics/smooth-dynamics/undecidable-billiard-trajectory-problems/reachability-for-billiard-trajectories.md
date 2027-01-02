# Reachability of open sets by trajectories of a fixed planar billiard is undecidable

There is an explicitly constructible bounded planar billiard table to which the halting problem of every Turing machine reduces: from a machine and an input one computes a boundary point and an open set that the orthogonal trajectory from the point meets exactly when the machine halts with a prescribed output pattern.

Let billiard tables, billiard flows and computable points be as in [billiard table](is-billiard-table.md), [billiard flow](billiard-flow.md) and [computable point](is-computable-point.md).

**Theorem.** There exists an explicitly constructible planar, bounded and finitely piecewise smooth billiard table $B$ with the following property. Given any Turing machine $M$, any integer $N \ge 0$, any input tape $t$, any integer $k \in \mathbb{Z}$ and any finite string $(t^*_{k-N}, \ldots, t^*_{k+N})$ of tape symbols, one can algorithmically construct a point $p \in \partial B$ and an open set $U \subset \mathbb{R}^2$ such that the billiard trajectory starting perpendicularly to $\partial B$ from $p$ intersects $U$ if and only if $M$ halts on $t$ with its head at position $k$ and outputs a tape whose entries $k-N, \ldots, k+N$ are $t^*_{k-N}, \ldots, t^*_{k+N}$ (Corollary 3 of the source). Consequently, deciding for this table whether a given orthogonal trajectory from a computable boundary point reaches a given computable open set is undecidable.

## Depends on

- [Is Billiard Table](is-billiard-table.md)
- [Billiard Flow](billiard-flow.md)
- [Is Computable Point](is-computable-point.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Cantor encoding of a binary tape and its head position](cantor-tape-and-head-encoding.md)
- [Cantor cylinders select a prescribed output window](cantor-blocks-for-output-patterns.md)

## Expansion

Use the table construction from the periodicity argument for a fixed reversible universal Turing machine. Give an effective translation of the machine and input into its initial tape, and account for how the prescribed output symbols and head position are represented at a halt of the universal machine. Establish that the orthogonal trajectory from the encoded initial boundary point reaches the boundary orthogonally at the code of the halting tape and head position exactly for the corresponding halt.

The matching halting codes are the intersection of the halting encoding image with a finite union of disjoint cylinder intervals, not the entire union of intervals. Construct a computable planar open neighborhood that contains the matching halting points and excludes every other halting point. Also show that the launched trajectories cannot enter this neighborhood along flight segments without a matching halt, including when the simulated computation never halts. This output-sensitive open-set reachability criterion is the one used for Turing completeness of steady Euler flows.

## Sources

- E. Miranda and I. Ramos, "Two-dimensional billiards are Turing complete", Proceedings of the National Academy of Sciences of the United States of America 123 (2026), no. 37, e2614500123, https://doi.org/10.1073/pnas.2614500123; read in arXiv:2512.19156v5 (Theorem 2 and Corollary 3 in Section 3, "Turing completeness of two-dimensional billiards", of arXiv:2512.19156v5).
