# Floating-point rounding

Rounding real numbers to floating-point values and the error it introduces, together with the exact rational value of each finite value of the core binary64 model, signed zeros included.

## Rounding to an integer

- [Nearest-integer rounding with ties to even](rne.md)
- [Rounding error bounded by the distances to neighbouring integers](abs-rne-sub-le-min.md)
- [Round to nearest integer](abs-rne-sub-le.md)
- [Rounding to the nearest integer is within one half](abs-rne-sub-le-half.md)
- [Ties to even for the nearest integer](even-rne-of-abs-sub-eq-half.md)
- [Rounding to nearest preserves integer upper bounds](rne-le-of-le.md)
- [Rounding to nearest preserves integer lower bounds](le-rne-of-le.md)

## Floating-point numbers and rounding

- [Binary floating-point numbers](is-float.md)
- [Floating-point numbers of a bounded format](is-float-in.md)
- [Exponent of the last place](ulp-exp.md)
- [Round to nearest, ties to even](fl.md)
- [Round to nearest, ties to even, with gradual underflow](fl-in.md)
- [Bounds on the scaled significand](scaled-bounds.md)
- [The rounding error at the scale of the last place](fl-sub-eq.md)
- [The relative error bound](abs-fl-sub-le.md)
- [The standard model for rounding](exists-fl-eq-mul-one-add.md)
- [Round to nearest for floating-point numbers](abs-fl-sub-le-of-is-float.md)
- [Floating-point numbers round to themselves](fl-eq-self.md)
- [Ties to even for floating-point rounding](even-of-abs-fl-sub-eq.md)
- [Bound on the rounded significand](abs-rne-le.md)
- [Rounding gives a floating-point number](is-float-fl.md)

## The normal range of a bounded format

- [In the normal range, rounding stays in the format](is-float-in-fl.md)
- [Round to nearest in a bounded format](abs-fl-sub-le-of-is-float-in.md)
- [The standard model in the normal range](exists-fl-eq-mul-one-add-of-normal.md)

## Sterbenz's lemma

- [The difference of floating-point numbers within a factor of two](exists-sub-eq-of-le.md)
- [Sterbenz's lemma](is-float-sub.md)
- [Sterbenz's lemma in a bounded format](is-float-in-sub.md)
- [Floating-point subtraction is exact under Sterbenz's condition](fl-sub-eq-sub.md)

## Error-free transformations

- [Error-free transformation of a product via fused multiply-add](error-free-transformation-of-a-product-via-fused-multiply-ad.md)
- [Error-free transformation of a sum (TwoSum, FastTwoSum)](error-free-transformation-of-a-sum.md)
- [Veltkamp splitting of a floating-point number](veltkamp-splitting.md)
- [Dekker's error-free product without a fused multiply-add](dekker-two-product.md)
- [Floating-point expansions](floating-point-expansions/README.md)

## IEEE arithmetic, double rounding and compilation

- [Binary floating-point format](binary-format.md)
- [Rounding modes](rounding-mode.md)
- [Rounding to an integer in a rounding mode](round-int.md)
- [Rounding in a bounded format](round.md)
- [Largest finite number](max-finite.md)
- [IEEE values of a binary format](value.md)
- [IEEE status flags](flags.md)
- [Rounding an exact result](round-result.md)
- [Basic operations](operation.md)
- [Total IEEE-style operation semantics with special values and exceptions](total-ieee-style-operation-semantics-with-special-values-and.md)
- [Double rounding is innocuous away from midpoints](fl-fl-eq-of-near.md)
- [Innocuous double rounding of sums](fl-fl-add.md)
- [Innocuous double rounding of products](fl-fl-mul.md)
- [Innocuous double rounding of quotients](fl-fl-div.md)
- [Innocuous double rounding of square roots](fl-fl-sqrt.md)
- [Innocuous double rounding of sums with gradual underflow](fl-in-fl-in-add.md)
- [Innocuous double rounding of products with gradual underflow](fl-in-fl-in-mul.md)
- [Innocuous double rounding of quotients with gradual underflow](fl-in-fl-in-div.md)
- [Innocuous double rounding of square roots with gradual underflow](fl-in-fl-in-sqrt.md)
- [Binary32 arithmetic evaluated in binary64](binary32-via-binary64.md)
- [Four-outcome comparison](compare.md)
- [`≤` is not a partial order with NaN](not-le-nan-and-not-is-partial-order.md)
- [Addition is commutative](eval-add-comm.md)
- [Multiplication is commutative](eval-mul-comm.md)
- [Addition is not associative](not-add-assoc.md)
- [Multiplication is not associative](not-mul-assoc.md)
- [Double rounding through an extended precision](double-rounding-through-an-extended-precision.md)
- [IEEE operations agree with rounding in the normal range](ieee-operations-agree-with-rounding-in-the-normal-range.md)
- [Core floating-point operations in the normal range](core-float-model-in-the-normal-range/README.md)
- [Rational values of the core binary64 model](rational-values-of-the-core-binary64-model/README.md)

## Semantics preservation of floating-point compilation

Which compiler transformations preserve floating-point semantics, in a model where each operation is a single IEEE
operation with a fixed rounding mode. Results are compared bit for bit or modulo NaN equivalence. Constant folding is
sound with identical operations and NaN policy, unobserved flags and no traps. So is commuting the operands of [addition](eval-add-comm.md) and [multiplication](eval-mul-comm.md) in the
canonical-NaN model. [Reassociation](not-add-assoc.md), contraction of a multiply and an add into a fused multiply-add,
and [evaluation in extended precision followed by rounding](double-rounding-through-an-extended-precision.md) are not.

- [Bit-for-bit and NaN-equivalent floating-point results](bit-for-bit-and-nan-equivalent-floating-point-results.md)
- [Constant folding preserves floating-point results](constant-folding-preserves-floating-point-results.md)
- [Contracting a multiply and an add into a fused multiply-add can change the result](contracting-a-multiply-and-an-add-into-a-fused-multiply-add.md)
- [Semantic preservation for floating-point programs in CompCert](compcert-semantic-preservation-for-floating-point-programs.md)

## Veltkamp splitting in binary floating-point arithmetic

- [Veltkamp splitting algorithm](veltkamp-split.md)
- [Nonoverlapping](nonoverlapping.md)

## FastTwoSum error-free transformation

- [Fast Two Sum](fast-two-sum.md)
- [Fast Two Sum fst](fast-two-sum-fst.md)
- [Is Float fast Two Sum fst](is-float-fast-two-sum-fst.md)
- [Is Float fast Two Sum snd](is-float-fast-two-sum-snd.md)
- [Fast Two Sum add](fast-two-sum-add.md)

## Related topics

- [Rounding error analysis](../rounding-error-analysis/README.md): error bounds for dot products, matrix products and LU factorization built on the relative error bound of $\mathrm{fl}$.
