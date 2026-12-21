# Bounding displacement by elapsed time

Let $f:ℝ→E$ take values in a real normed space. Suppose that at each $t$ in $[a,b]$ it has derivative $v(t)$ within that interval, and that $‖v(t)‖≤C$ for $a≤t<b$. Then $‖f(x)-f(a)‖≤C(x-a)$ for every $x$ in $[a,b]$.

Source: Mathlib, [`norm_image_sub_le_of_norm_deriv_le_segment'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L326 "norm_image_sub_le_of_norm_deriv_le_segment'").
