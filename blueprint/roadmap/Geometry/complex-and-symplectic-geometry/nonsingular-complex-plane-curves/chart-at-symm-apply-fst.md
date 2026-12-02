# Chart At symm apply fst

For `f` analytic with nonzero derivative at every zero, use the distinguished charts of
`ComplexPlaneCurve.chartedSpace hf hreg`. The inverse of the chart at `p` is a parametrization of
the zero set near `p` by the first coordinate, when the partial derivative of `f` in the second
variable does not vanish at `p`: for `z` in the target, `(chartAt ℂ p).symm z` has first coordinate
`z`.
