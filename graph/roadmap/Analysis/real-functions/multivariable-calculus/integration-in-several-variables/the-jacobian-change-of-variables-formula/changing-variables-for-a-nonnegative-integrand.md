# Changing variables for a nonnegative integrand

Let $E$ be a finite-dimensional real normed space with its Borel sets and an additive Haar measure $μ$. Let $S⊆E$ be measurable and $f:E→E$ injective on $S$. Suppose $A_x$ is a Fréchet derivative of $f$ within $S$ at each $x∈S$. For any extended nonnegative function $g:E→[0,∞]$, the lower integral of $g$ over $f(S)$ equals the lower integral over $S$ of $|\det A_x|\,g(f(x))$, with measure $μ$ on both sides. Here $A_x:E\to E$ is continuous and real-linear, and $\det A_x$ is its determinant. The lower integral is the nonnegative integral with values in $[0,+\infty]$; $g$ need not be measurable, and $0\cdot(+\infty)=0$ in this range.

Source: Mathlib, [`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Jacobian.lean#L1184 "MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul").
