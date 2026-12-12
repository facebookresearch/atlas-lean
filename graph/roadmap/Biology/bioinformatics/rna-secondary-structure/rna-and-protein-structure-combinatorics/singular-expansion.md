# Singular expansion of `𝐃_g`

**Singular expansion of `𝐃_g`** (Li–Reidys 2016, Theorem 8, equations (10) and (11)): let
`g ≥ 1`, `λ ≥ 1`, `r ≥ 1` and `λ ≤ r + 1`. There are a neighbourhood `U` of `1` in `ℂ` and
functions `ρ`, `δ_g` and `c_g` from `ℂ` to `ℂ` such that:

* for every `y ∈ U`, `x = ρ(y)` solves `𝐁(x, y)² - 4(x²y)^r 𝐀(x, y) = 0`, and for real `y ∈ U`
  it is the least positive real solution `rho λ r y`;
* `δ_g` is analytic at `1` with `δ_g(1) ≠ 0`, and
  `𝐃_g(x, y) = δ_g(y) (ρ(y) - x)^{-(6g-1)/2} (1 + o(1))` as `x → ρ(y)` in the disc
  `|x| < |ρ(y)|`, uniformly for `y ∈ U`: for every `ε > 0` there is `η > 0` such that
  `|𝐃_g(x, y) (ρ(y) - x)^{(6g-1)/2} - δ_g(y)| ≤ ε |δ_g(y)|` (principal complex power) whenever
  `y ∈ U`, `|x| < |ρ(y)|` and `|x - ρ(y)| < η`;
* `c_g` is continuous and nonzero on `U`, and
  `[xⁿ] 𝐃_g(x, y) = c_g(y) n^{(6g-3)/2} ρ(y)^{-n} (1 + O(n⁻¹))` uniformly for `y ∈ U`: there
  are `K` and `N` such that, for `y ∈ U` and `n ≥ N`, the difference between `[xⁿ] 𝐃_g(x, y)`
  and `c_g(y) n^{(6g-3)/2} ρ(y)^{-n}` has absolute value at most `K / n` times that of the
  latter.

Here `𝐃_g(x, y)` is `genFunValue g λ r x y` and `[xⁿ] 𝐃_g(x, y)` is `coeffAt g λ r n y`.

## Sources

- T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*, arXiv:1606.06956 (2016), Theorem 8, equations (10) and (11).
