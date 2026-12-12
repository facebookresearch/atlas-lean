# Solution of the Kermack–McKendrick age-of-infection model

On `[0, T]`, with initial
fraction `x₀`, initial age density `g` and infection rate `τ`, the density `n(t, a)` satisfies

* `∂ₜ n + ∂ₐ n = 0` along characteristics, with `n(0, a) = x₀ g(a)` for `a ≥ 0` and
  `n(t, 0) = S(t) ∫_0^∞ n(t, a) τ(a) da` for `0 < t ≤ T`, where `S(t) = susceptible n t`, in
  the sense of `McKendrickVonFoerster.IsSolution` with balance term `0`;
* `a ↦ n(t, a)` and `a ↦ n(t, a) τ(a)` are integrable on `(0, ∞)` for every `t ∈ [0, T]`.

Values at negative times or ages are not read.

## Sources

- Foutel-Rodier et al., J. Math. Biol. 85 (2022), article 43, Section 1.2, Eq. (1).
