# Admissible

A finite, nonempty oriented range tree originating at `x₀ ≥ 0`. Range `0` is the unique
founding range without a parent, with `b = x₀`; every other range `i` has a parent `j` listed
before it, and its birth time lies on the parent's line: `d_j ≤ b_i ≤ b_j`. Each range has
`0 ≤ d ≤ y ≤ o ≤ b ≤ x₀`; its fossil ages are distinct, positive, listed from oldest to youngest
and lie in `[y,o]`; `o` is a fossil age, or the range is sampled only at the present with `o = 0`;
a range with an extant sample has `d = y = 0`, any other range has `y` among its fossil ages.
If `μ = 0` no range has `d > 0`, and if `ρ = 1` every range with `d = 0` has an extant sample.
