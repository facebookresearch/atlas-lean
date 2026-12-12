# A monic first argument turns coprimality into a unit test

Let $R$ be a commutative ring with identity, $f\in R[X]$ monic and $g\in R[X]$ arbitrary. The resultant at the natural degrees (zero for a zero input) is a unit in $R$ if and only if $f$ and $g$ generate the unit ideal of $R[X]$: equivalently, there are $u,v\in R[X]$ with $uf+vg=1$. No field or integral-domain assumption is required.

## Sources

- The Stacks Project, *Commutative Algebra*, [Example 10.143.12 (Tag 00UA)](https://stacks.math.columbia.edu/tag/00UA), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for the nonvanishing and coprimality criterion in the residue field for two monic polynomials. The unit criterion for an arbitrary commutative ring with just the first polynomial monic is not stated there.
- Pinned Mathlib: [Polynomial.isUnit_resultant_iff_isCoprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L889 "Polynomial.isUnit_resultant_iff_isCoprime").
