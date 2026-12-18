# Is Consistent

One-sided Gibbs consistency for a normalized potential `φ`: for every time `n`,
pattern `a`, and measurable test function `h` depending only on coordinates `ω k`
with `k < n`, if both weighted integrands
`(if ω n = a then 1 else 0) * h ω` and
`Real.exp (φ n (Function.update ω n a)) * h ω` are integrable with respect to `μ`,
their integrals with respect to `μ` are equal. When the exponential at the updated
train depends only on the past, this identity characterizes a version of the
conditional probability of `ω(n) = a` given the past.
