# Translates of a unit interval converge weakly to zero

In $L^2(\mathbb R)$ with Lebesgue measure, let $f_n$ equal one on $(n,n+1)$ and zero elsewhere. Then $f_n$ converges weakly to zero: for every $g\in L^2(\mathbb R)$ its pairing with $f_n$ tends to zero. The convergence is not in norm, since each interval has length one and $\|f_n\|_2=1$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Indicator function of a set](../../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): the supports are eventually disjoint from the support of any one compactly supported test.
- [Testing weak convergence on a dense subset of a Hilbert space](testing-weak-convergence-on-a-dense-set.md)
- [Integral of a constant on a set](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §8.6, Example 8.43, p. 207](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=21), for the translating sequence, its weak but not strong convergence and the compact-support test; Theorem 8.40, pp. 205–206, gives the dense-set test. The norm $1$ here specializes [the indicator norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Indicator.lean#L133-L137) to exponent two and [an open interval of length one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L104-L108).
