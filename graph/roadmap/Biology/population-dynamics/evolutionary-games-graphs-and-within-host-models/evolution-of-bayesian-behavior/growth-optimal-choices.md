# Three-case choice set of the binary choice model

For a measure `κ` on `ℝ × ℝ`, the set is
* `{1}` if `∫⁻ ofReal (y.2 / y.1) dκ(y) < 1`;
* otherwise `{0}` if `∫⁻ ofReal (y.1 / y.2) dκ(y) < 1`;
* otherwise the set of `c ∈ [0, 1]` at which `y ↦ (y.1 - y.2) / (c * y.1 + (1 - c) * y.2)` is
  `κ`-integrable with integral `0`.

The two lower integrals take values in `[0, ∞]`, `ENNReal.ofReal` sends negative numbers to `0`,
and Mathlib's convention `x / 0 = 0` applies. When `κ` is the law of the offspring numbers
`(x_a, x_b)` of the actions `a` and `b`, positive almost surely, the two lower integrals are
`E[x_b / x_a]` and `E[x_a / x_b]`, and the three cases are those of the source's formula for the
growth-optimal choice.

## Sources

- A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory", iScience 24(8) (2021), 102853, equations (2) and (3), and STAR Methods, equations (15), (16), (19) and (20).
