# Pointwise bounded real measurable functions

For a measurable space \((S,\Sigma)\), \(B_b(S;\mathbb R)\) is the real normed space of measurable functions \(f:S\to\mathbb R\) with bounded range, pointwise equality and operations, and\n\n$$\lVert f\rVert_\infty=\sup\bigl(\{0\}\cup\{|f(x)|:x\in S\}\bigr).$$\n\nThe empty-source norm is zero.

## Construction

The real-valued subspace of pointwise bounded complex measurable functions gives the same carrier via ofReal and real part. The complex inclusion preserves the supremum norm. Taking real parts of uniform complex simple approximants gives finite-range real approximants.

## Depends on

- [σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Pointwise bounded measurable complex function](../../../measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/bounded-measurable-function.md)

## Proof depends on

- [Uniform measurable simple-function approximation](../../../measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/exists-simple-func-norm-sub-lt.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). §2, measurable/simple functions and bounded integrands, pp. 294–295.
- ATLAS specification at public revision 13b76fcbc1d51013d8c1945447e05d949dc7141a. [Source edition](https://github.com/facebookresearch/atlas-lean/blob/13b76fcbc1d51013d8c1945447e05d949dc7141a/MathlibExt/MeasureTheory/Function/BoundedMeasurable.lean). BoundedMeasurableFunction, its supremum norm, and exists_simpleFunc_norm_sub_lt; use the real-valued subspace, with pointwise equality.
