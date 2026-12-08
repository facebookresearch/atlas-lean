# Taylor Smoothness Class

The Taylor smoothness class `F_{T,p}(C; X)`: functions `g` that are `p - 1` times
differentiable at `0` from within `X` in the classical sense and whose order-`p - 1`
Taylor polynomial at `0` approximates `g` on `X` with remainder at most `C * |x| ^ p`.
Classical differentiability means each lower iterated derivative within `X` exists in a
relative neighbourhood of `0` in `X` (for `j < p - 2`, `∀ᶠ y in 𝓝[X] 0` the `j`-th
derivative is differentiable within `X` at `y`), and, when `2 ≤ p`, the `(p - 2)`-nd
iterated derivative is differentiable within `X` at `0`; there is no differentiability
condition when `p = 1`. The neighbourhood requirement rules out junk values of
`iteratedDerivWithin` (which is `0` where the derivative does not exist).
The source takes `g : X → ℝ`; here `g : ℝ → ℝ` with every condition relativized to `X`.
