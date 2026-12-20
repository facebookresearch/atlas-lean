# Kahan compensated summation

Kahan's compensated summation adds floating-point numbers $x_1, \dots, x_N$ with a running sum and a correction: each step subtracts the previous correction from the next summand, adds the result to the running sum, and computes the new correction $c = (t - s) - y$ from the rounded values. Its error bound is [Theorem 8 of Goldberg's survey](../kahan-compensated-summation-error-bound.md).

- [Kahan's compensated summation algorithm](kahan-summation-algorithm.md)
- [Relative errors of the operations in Kahan's compensated summation](relative-errors-in-kahan-summation.md)

## Related topics

- [Rounded summation error bound](../rounded-summation-error-bound/README.md): sequential rounded summation and its forward error.
- [Floating-point rounding](../../floating-point-rounding/README.md): rounding to nearest, ties to even, and the standard model.

## Sources

D. Goldberg, *What Every Computer Scientist Should Know About Floating-Point Arithmetic*, ACM Computing Surveys 23(1) (1991), 5–48, Theorem 8, p. 34, and its proof in the Appendix, pp. 45–47.
