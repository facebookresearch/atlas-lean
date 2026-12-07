# Area of a planar set from its vertical sections

Let `E ⊆ ℝ × ℝ` be a measurable set,
`f` and `g` continuous real functions and `a ≤ b`. If `E` has no point `(x, y)` with `x ∉ [a, b]`,
and for every `x ∈ (a, b)` the vertical section `{y | (x, y) ∈ E}` contains the open interval
`(f x, g x)` and lies in the closed interval `[f x, g x]`, then the Lebesgue measure of `E` is
`∫ x in a..b, max (g x - f x) 0`.

## Sources

- derived here from Tonelli's theorem (`Measure.prod_apply`): the section over each `x ∈ (a, b)` has length `max (g x - f x) 0`, and the sections over `a` and `b` lie on two lines, a null set.
