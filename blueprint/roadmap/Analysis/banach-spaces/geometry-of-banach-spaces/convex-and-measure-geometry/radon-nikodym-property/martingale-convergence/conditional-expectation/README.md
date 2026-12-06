# Bochner conditional expectation

Let \(E\) be a real or complex Banach space, \(P\) a probability measure and A0 a sub-\(\sigma\)-algebra. Bochner conditional expectation on \(L^1(P;E)\) is the continuous real-linear operator obtained by extending its action on integrable simple functions: \(\sum_{i}\) 1_(\(A_{i}\)) \(x_{i}\) is sent to \(\sum_{i}\) \(E\)[1_(\(A_{i}\))|A0] \(x_{i}\). The scalar conditional expectations use the same probability measure. Its values are \(L^1\) classes.

## Idea

The scalar indicator construction extends in L1 to Banach-valued functions. Measurability and set integrals characterize the result, while norm estimates give contraction in every exponent from one to infinity.

## Statements

- [Conditional expectation of Bochner integrable functions](bochner-conditional-expectation.md)
- [Conditional expectation contracts Bochner Lp](conditional-expectation-contraction.md)
- [Bochner conditional expectation is integrable](conditional-expectation-integrable.md)
- [The conditional expectation of the norm bounds the norm](conditional-expectation-pointwise-norm.md)
- [Conditional expectation preserves finite or infinite exponent Lp membership](conditional-expectation-lp-membership.md)
- [Conditional expectation decreases the Lp norm](conditional-expectation-lp-norm.md)
- [Conditional expectation preserves addition of integrable functions](conditional-expectation-addition.md)
- [Conditional expectation commutes with real or complex scalars](conditional-expectation-scalar-multiplication.md)
- [The totalized Bochner conditional expectation representative](conditional-expectation-representative.md)
- [The conditional expectation representative is the L1 operator almost everywhere](conditional-expectation-l1-representative.md)
- [Set integrals characterize Bochner conditional expectation](bochner-conditional-expectation-characterization.md)

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). §1.1 equations (1.2)–(1.5)
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.condExpL1CLM](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConditionalExpectation/CondexpL1.lean#L321).
