# Analyticity of the complex gradient of a harmonic function

Let $u:\mathbb C\to\mathbb R$ and $z_0\in\mathbb C$. Suppose $u$ is harmonic at $z_0$: it is twice continuously differentiable over $\mathbb R$ at $z_0$, and its Laplacian vanishes on a neighborhood of $z_0$. In the coordinates $z=x+iy$, the complex-valued function

$$
z\longmapsto \frac{\partial u}{\partial x}(z)-i\frac{\partial u}{\partial y}(z)
$$

is complex analytic at $z_0$. Here the coordinate partials are the real derivative applied to the directions $1$ and $i$, respectively.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`HarmonicAt.analyticAt_complex_partial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Harmonic/Analytic.lean#L64 "HarmonicAt.analyticAt_complex_partial"), for the pointwise statement; [`InnerProductSpace.HarmonicAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean#L41 "InnerProductSpace.HarmonicAt"), for harmonicity at a point.
- George Cain, [*Complex Analysis*](https://cain.math.gatech.edu/winter99/complex.html), online text (copyright 1999, 2001), [chapter 7, §7.2](https://cain.math.gatech.edu/winter99/ch7.pdf#page=4), printed pp. 7.3–7.4: the Cauchy–Riemann calculation for this function in the construction on a simply connected plane region.
