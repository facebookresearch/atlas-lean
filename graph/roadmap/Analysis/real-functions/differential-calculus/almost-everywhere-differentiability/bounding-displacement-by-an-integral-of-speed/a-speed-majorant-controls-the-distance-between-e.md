# A speed majorant controls the distance between endpoints

For $a≤b$, let $f:ℝ→E$ take values in a real normed space, be continuous on $[a,b]$ and be differentiable on $(a,b)$. Suppose a real function $B$ is Lebesgue integrable on the interval and $‖f′(t)‖≤B(t)$ there for almost every interior point. Then $‖f(b)-f(a)‖≤∫_a^b B(t)\,dt$.

Source: Mathlib, [`norm_sub_le_integral_of_norm_deriv_le_of_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/DistLEIntegral.lean#L42 "norm_sub_le_integral_of_norm_deriv_le_of_le").
