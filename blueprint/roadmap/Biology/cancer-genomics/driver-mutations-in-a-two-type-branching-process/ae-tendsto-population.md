# Almost sure exponential growth of the non-target types

Let `M` be a model whose type
graph is acyclic, whose root is not the target, whose root fitness is positive, `λ > 0`, in
which every type other than the root and the target is less fit than the root, `λ(x) < λ`, and
whose target has no outgoing edge. Start from `z` root cells. Then there is a random variable
`W` of the driving steps, whose law is the binomial–Erlang mixture with `z` trials, success
probability `λ/α` and rate `λ/α` (the law of a sum of `K` independent exponential variables of
rate `λ/α` with `K` binomial with `z` trials and success probability `λ/α`), such that for
almost every driving sequence `ω` of law `M.inputMeasure` and every type `x` other than the
target,

$$\lim_{t \to \infty} e^{-\lambda t} Z_x(t) = W(\omega)\, \Phi_x,$$

where `Φ_1 = 1` and `Φ_x = φ_x / (λ - λ(x))` for the other types.

## Sources

- M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866, Materials and methods, Theorem 3.
