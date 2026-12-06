# Local polynomial factorizations for Goldfeld's condition (C2)

Let `p` be a prime, `χ_p ∈ {0, 1, -1}`, and write `X = p^{-s}`.

* If `a` is real with `|a| ≤ 2√p`, there are complex numbers `α, β, α', β'` of absolute value at
  most `√p` with

$$\frac{1 + a X + p X^2}{1 - \chi_p a X + \chi_p^2 p X^2}
    = \frac{(1 + \alpha X)(1 + \beta X)}{(1 + \alpha' X)(1 + \beta' X)},$$

stated as an identity of polynomials in `X` after clearing denominators.
* If `|a| ≤ 1`, the same holds for `(1 + a X)/(1 - χ_p a X)`.

*Application.* Let `f` be a normalized newform of weight two on `Γ₀(N)`, `χ` the quadratic
character of a discriminant prime to `N`, and `λ` completely multiplicative with `λ(p) = -1`.
Assume, as inputs that this lemma does not prove, that the Euler-product formulas identify the
Euler factors of `L(f ⊗ χ, s) / L(f ⊗ λ, s)` at `p ∤ N` and at `p ∣ N` with the two quotients
above for `a = a_p(f)`, and that `a_p(f)` is real with `|a_p(f)| ≤ 2√p` at `p ∤ N` and
`|a_p(f)| ≤ 1` at `p ∣ N`. Then those Euler factors have the shape of Oesterlé's condition (C2).

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, condition (C2) of §3 and §§2.1–2.2.
