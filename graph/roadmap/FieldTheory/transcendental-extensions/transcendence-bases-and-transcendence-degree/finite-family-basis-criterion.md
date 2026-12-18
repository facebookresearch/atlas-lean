# A finite family criterion for a transcendence basis

Let $R$ be a commutative ring with identity and $A$ a commutative unital $R$-algebra with no zero divisors. Suppose the scalar action is faithful: scalars acting identically on all of $A$ are equal. Let $(y_i)_{i\in I}$ be a family in $A$ with $I$ finite, possibly empty. Write $S=R[y_i:i\in I]$ for the subalgebra it generates.

Suppose every element of $A$ satisfies a nonzero polynomial over $S$, and

$$
|I|\leq\operatorname{trdeg}_R A.
$$

Then $(y_i)_{i\in I}$ is a transcendence basis over $R$: the family is algebraically independent and its range is maximal among algebraically independent subsets of $A$. Here transcendence degree is the supremum of the cardinalities of such independent subsets. Algebraic independence means injectivity of the polynomial evaluation map.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean#L487 "Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite") for the criterion, [`Algebra.trdeg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Basic.lean#L44 "Algebra.trdeg"), [`AlgebraicIndependent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Defs.lean#L53 "AlgebraicIndependent"), [`IsTranscendenceBasis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Defs.lean#L172 "IsTranscendenceBasis") and [`IsAlgebraic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Defs.lean#L45 "IsAlgebraic") for the conventions.
