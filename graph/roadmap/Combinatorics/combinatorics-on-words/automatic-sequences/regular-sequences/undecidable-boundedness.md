# Boundedness of a regular sequence is undecidable

Let $k\ge 2$ be fixed, and let $S$ be a ring with $\mathbb Q\subseteq S\subseteq\mathbb A$, where $\mathbb A$ is the field of real algebraic numbers. Given a $k$-regular sequence $f$ over $S$, no algorithm decides whether there is a constant $C$ with $|f(n)|\le C$ for every $n\ge 0$. The sequence is given by a finite linear representation (or equivalent kernel recurrences with initial values); a real algebraic entry is specified by its minimal polynomial and a rational isolating interval.

## Depends on

- [Regular sequences over a ring](k-regular-sequences-over-a-ring.md)
- [Bounded sequences](../../../../Analysis/sequences-and-series/summability/permanent-summability-methods/is-bounded.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Boundedness of all products of two matrices is undecidable](../../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/boundedness-of-matrix-products/boundedness-of-all-products-of-two-matrices-is.md)
- [Testing matrix digit products entry by entry](entrywise-matrix-decisions.md)

## Remarks

The coefficient restriction matters: boundedness **is** decidable for regular sequences given by a representation with integer matrices. Remark 3.3 cites Mandel and Simon for nonnegative integer matrices and Jacob for general integer matrices.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.4, Theorem D and its proof, Remark 3.3 and Lemma 3.4. The proof cites Blondel and Tsitsiklis, “The boundedness of all products of a pair of matrices is undecidable”, *Systems & Control Letters* 41 (2000), 135–140.
