# Two-population Wright–Fisher law with mutation and migration

For rates `mX t`, `mY t`, `u`, `v` in `[0, 1]` and a probability law `μ₀` of the counts at the
split, `law MX MY mX mY u v μ₀ t (a, b)` is the probability that, in generation `t` after the
split, `a` of the `MX t` gene copies of `X` and `b` of the `MY t` gene copies of `Y` carry the
derived allele. Each gene copy of generation `t + 1` of `X` copies a parent drawn uniformly from
`X` with probability `1 - mX t` and from `Y` with probability `mX t`, independently, and then
mutates from the ancestral to the derived allele with probability `u` and from the derived to the
ancestral allele with probability `v`; likewise in `Y` with `mY t`. Given counts `(a, b)` in
generation `t`, the counts in generation `t + 1` are independent with laws
`Bin(MX (t + 1), f ((1 - mX t) x + mX t y))` and `Bin(MY (t + 1), f ((1 - mY t) y + mY t x))`,
where `x = a / MX t`, `y = b / MY t` and `f z = (1 - v) z + u (1 - z)`; the binomial weights are
`(bernsteinPolynomial ℝ M j).eval p`. Frequencies follow Lean's convention `a / 0 = 0`, so a
population with no gene copies in generation `t` has frequency `0` there. This is the
Wright–Fisher model of binomial sampling with mutation
(Ewens, *Mathematical Population Genetics I*, 2nd ed., Springer (2004), Chapter 3), run in two
populations with migration between them and sizes that change over time.
