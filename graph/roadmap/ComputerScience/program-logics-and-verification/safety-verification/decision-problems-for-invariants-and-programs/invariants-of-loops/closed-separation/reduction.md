# Failure of infinite correspondence reduces to closed separation

Consider the predicate on codes of nine pairs of nonempty words over $\{0,2\}$ that the input is valid and **no** infinite index sequence gives equal concatenations. It many-one reduces to existence of a closed semilinear separating invariant in $\mathbb C^3$ for nine rational $3\times 3$ matrices, with $x=(0,1,1)^T$ and $y=0$.

A total map computed by a multi-stack machine sends valid inputs to their quaternary matrices and malformed inputs to nine zero matrices, always with these same points. Its output admits such an invariant if and only if the input satisfies the predicate.

**Coding convention.** Use natural numbers in binary: an initial $1$ followed by the payload, with zero invalid. The input payload lists $u_1,v_1,\ldots,u_9,v_9$ in order, each word of length $m>0$ given by $1^m0$ and then $m$ bits ($0$ for digit $0$, $1$ for digit $2$). The output lists the matrices in index order, row by row, then $x,y$ in coordinate order. Each reduced fraction has a sign bit ($1$ for negative), then the numerator magnitude and positive denominator, each natural $n$ written $1^n0$. Negative zero, incomplete records and trailing bits are invalid. Invalid target codes do not count as yes-instances.

## Depends on

- [Quaternary matrices for infinite correspondence](quaternary-matrices.md)
- [The infinite Post correspondence problem](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem.md)
- [Instance](../instance.md)
- [Is Complex Semilinear](../is-complex-semilinear.md)
- [Is Separating Invariant](../is-separating-invariant.md)
- [Has Closed Separating Invariant](../has-closed-separating-invariant.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../../../concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Sources

- Nathanaël Fijalkow, Engel Lefaucheux, Pierre Ohlmann, Joël Ouaknine, Amaury Pouly and James Worrell, *On the Monniaux Problem in Abstract Interpretation*, authors’ [arXiv:1907.08257v1](https://arxiv.org/pdf/1907.08257v1) (2019), §3, pp. 6–7 (separation), and §4.1, pp. 10–12 (construction and equivalence for valid inputs). The [arXiv listing](https://arxiv.org/abs/1907.08257v1) links the [SAS 2019 proceedings chapter](https://doi.org/10.1007/978-3-030-32304-2_9), *Static Analysis*, LNCS 11822, pp. 162–180 (not read; unverified).
