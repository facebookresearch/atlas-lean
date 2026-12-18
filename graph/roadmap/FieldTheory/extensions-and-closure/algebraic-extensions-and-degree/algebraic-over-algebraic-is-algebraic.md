# An algebraic extension of an algebraic extension is algebraic

Let $k \subseteq E \subseteq F$ be fields. If $E$ is algebraic over $k$ and $F$ is algebraic over $E$, then $F$ is
algebraic over $k$.

## Remarks

The credited Mathlib declaration has weaker hypotheses: it is stated for a tower of algebras $R \to S \to A$ over commutative rings in which $S$ has no zero divisors.

## Sources

- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (compiled 14 July 2026), Chapter 9 (Fields), Lemma 9.8.8, Tag 09GJ, <https://stacks.math.columbia.edu/tag/09GJ>.
- J. S. Milne, *Fields and Galois Theory*, course notes, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>: Chapter 1, Corollary 1.31, pp. 19–20.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Algebra.IsAlgebraic.trans`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Integral.lean#L362 "Algebra.IsAlgebraic.trans").
