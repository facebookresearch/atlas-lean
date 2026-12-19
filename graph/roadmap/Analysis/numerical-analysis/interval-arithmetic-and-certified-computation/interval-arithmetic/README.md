# Interval arithmetic

Interval arithmetic computes with sets of reals: each operation on intervals returns an interval containing every result of the operation on members of its arguments. Evaluating an arithmetic expression this way encloses the range of the function it computes (the fundamental theorem of interval arithmetic). Repeated occurrences of a variable can make the enclosure strict (the dependency effect, as for $x - x$), though they need not (for $x + x$ on $[0, 1]$ it is exact). For intervals with floating-point endpoints, an expression in which every variable occurs at most once gives the exact range. Widths add under sums and differences, $w(X + Y) = w(X - Y) = w(X) + w(Y)$ (Mathlib's `NonemptyInterval.length_add` and `NonemptyInterval.length_sub`; S. M. Rump, *Verification methods: Rigorous results using floating-point arithmetic*, Acta Numerica 19 (2010), 287–449, Section 5.2, (5.7) and (5.8)), while the width of a product is bounded by magnitudes times widths. With outward rounding the same enclosure holds in floating-point arithmetic, which makes interval methods a tool for verified computation.

- [Interval](interval.md)
- [Interval arithmetic operations](interval-arithmetic-operations.md)
- [Interval evaluation of an arithmetic expression](interval-evaluation-of-an-expression.md)
- [Interval evaluation encloses the range](interval-evaluation-encloses-the-range.md)
- [Dependency effect of interval evaluation](dependency-effect-of-interval-evaluation.md)
- [Interval evaluation is exact for single occurrences](interval-evaluation-is-exact-for-single-occurrences.md)
- [Width of an interval](width.md)
- [Width of a product of intervals](width-of-a-product-of-intervals.md)

## Related topics

- [Floating-point interval arithmetic with directed rounding is sound](../floating-point-interval-arithmetic-with-directed-rounding-is.md)
