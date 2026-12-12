# The cardinality bound for an algebraic extension of domains

Let $R$ and $L$ be commutative integral domains with a unital $R$-algebra structure on $L$. Assume $L$ is torsion-free as an $R$-module: multiplication by a nonzero scalar is injective. Assume also that every $x\in L$ is algebraic over $R$, meaning some nonzero polynomial in $R[X]$ vanishes at $x$ after its coefficients are mapped to $L$.

Writing $\aleph_0$ for the cardinality of the natural numbers, one has

$$|L|\ \leq\ \max\{|R|,\aleph_0\}.$$

Here $|L|$ counts elements of the underlying set, not the rank of $L$ as a module. The bound does not assume finite generation or a monic polynomial for each element. Both cardinalities are read in a common universe, also when the rings were originally defined in different ones.

## Sources

- The Stacks Project, [Lemma 9.8.9 (Tag 09GK)](https://stacks.math.columbia.edu/tag/09GK), statement revision `611da6686f6e84cb98fe2176cba2d33e8c702d0f`, for this upper bound when both rings are **fields**. The more general claim for integral domains under the stated hypotheses is the pinned theorem.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.IsAlgebraic.lift_cardinalMk_le_max](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Cardinality.lean#L49 "Algebra.IsAlgebraic.lift_cardinalMk_le_max").
