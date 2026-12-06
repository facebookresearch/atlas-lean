# Conditional expectation contracts Bochner Lp

For a real or complex Banach \(E\) on a probability space, conditional expectation is a linear contraction on Bochner \(L^p\) for 1 ≤ \(p\) ≤ ∞. Its pointwise norm is at most the conditional expectation of the norm, almost everywhere.

## Proof outline

For a probability measure and \(p\)≥1, \(L^p\) embeds into \(L^1\), so conditional expectation is defined on each \(L^p\) class. almost-everywhere invariance and addition/scalar identities make it a scalar-linear map. MemLp.condExp gives \(L^p\) membership and the \(L^p\) norm inequality gives contractivity, including \(p\)=∞. The pointwise norm bound gives the final assertion; no approximation by simple functions in \(L^\infty\) is needed.

## Depends on

- [Conditional expectation of Bochner integrable functions](bochner-conditional-expectation.md)
- [The space $L^p$ of a measure](../../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Set integrals characterize Bochner conditional expectation](bochner-conditional-expectation-characterization.md)
- [The conditional expectation of the norm bounds the norm](conditional-expectation-pointwise-norm.md)
- [Conditional expectation preserves finite or infinite exponent Lp membership](conditional-expectation-lp-membership.md)
- [Conditional expectation decreases the Lp norm](conditional-expectation-lp-norm.md)
- [Conditional expectation preserves addition of integrable functions](conditional-expectation-addition.md)
- [Conditional expectation commutes with real or complex scalars](conditional-expectation-scalar-multiplication.md)
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). §1.1 conditional Jensen and contractivity
