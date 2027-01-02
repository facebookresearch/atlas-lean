# Independent fair bits from a uniform number

For $0\le r<1$ let $b_j(r)$ be the $j$th digit after the binary point, numbering from $1$ and taking the terminating expansion at dyadic rationals. Thus $b_j(r)$ is the remainder of $\lfloor 2^j r\rfloor$ modulo $2$.

If $R$ is uniform on $[0,1)$ with respect to Lebesgue measure, then the random variables $B_j=b_j(R)$, $j\ge 1$, are mutually independent and satisfy

$$
\mathbb P(B_j=0)=\mathbb P(B_j=1)=\tfrac12.
$$

## Depends on

- [Fractional digits on the half-open unit interval](../../../../NumberTheory/digits-numeration/numeration-automatic/recovering-a-real-number-from-its-fractional-dig/reconstruction-on-the-half-open-unit-interval.md)
- [The law of a uniform random variable](../../../../Probability/distributions/uniform-laws-relative-to-a-reference-measure/the-law-of-a-uniform-random-variable.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Lebesgue measure of a left-closed, right-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/left-closed-interval.md)

## Sources

- L. Devroye, L. Györfi and G. Lugosi, [*A Probabilistic Theory of Pattern Recognition*](https://luc.devroye.org/LucDevroye+LaszloGyorfi+GaborLugosi-AProbabilisticTheoryOfPatternRecognition-10.1007_978-1-4612-0711-5-1996.pdf#page=124), Springer (1996), §7.1, proof of Theorem 7.1, p. 112 (joint law of the digits).
- Mathlib, [`Real.digits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/OfDigits.lean#L111-L114), for the digit convention with base $2$ and index $j-1$.
