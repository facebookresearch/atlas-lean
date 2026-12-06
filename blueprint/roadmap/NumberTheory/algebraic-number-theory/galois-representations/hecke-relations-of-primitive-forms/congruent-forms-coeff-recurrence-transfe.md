# Congruent forms modulo λ satisfy the same coefficient recurrences modulo λ

**Congruent forms modulo λ satisfy the same coefficient recurrences modulo λ** (Deligne–Serre,
§6.8). Let `O` be a local subring of `ℂ`, with maximal ideal `𝔪`; for instance the valuation ring
of a finite place `λ'` of a number field `K' ⊂ ℂ`. Write `InMax O z` for `z ∈ 𝔪`. Let
`f = ∑ cₙ qⁿ` and `f' = ∑ c'ₙ qⁿ` be modular forms on `Γ₁(N)` of weights `k` and `k'`, with every
`cₙ ∈ O` and `f ≡ f' (mod 𝔪)`: `cₙ - c'ₙ ∈ 𝔪` for every `n`. Then:
* some `cₙ` lies outside `𝔪` if and only if some `c'ₙ` does: `f ≢ 0 (mod 𝔪)` if and only if
  `f' ≢ 0 (mod 𝔪)`;
* for every natural number `p`, all `e, e' ∈ O` with `e ≡ e' (mod 𝔪)` and every `a ∈ O`: if
  `c_{pn} + e c_{n/p} ≡ a cₙ (mod 𝔪)` for every `n`, with `c_{n/p} = 0` when `p ∤ n`, then
  `c'_{pn} + e' c'_{n/p} ≡ a c'ₙ (mod 𝔪)` for every `n`, with `c'_{n/p} = 0` when `p ∤ n`.

The scalars `e` and `e'` are arbitrary elements of `O` with `e ≡ e' (mod 𝔪)`, tied neither to `p`
nor to the weights, so the second item transfers a coefficient recurrence from `f` to `f'`.

**Remark.** Let `f` and `f'` be of types `(k, ε)` and `(k', ε')` on `Γ₀(N)`, let `p ∤ N` be a
prime, and take `e = ε(p) p^(k-1)` and `e' = ε'(p) p^(k'-1)`, assumed in `O` and congruent modulo
`𝔪`. By formula (1.6.1), the coefficient of `qⁿ` in `f | T_p` is `c_{pn} + e c_{n/p}`, and
likewise for `f'`. The hypothesis of the second item then says `f | T_p ≡ a f (mod 𝔪)`, which for
`O` the valuation ring of `λ'` is (6.6.1): `f` is an eigenvector of `T_p` modulo `λ'` with
eigenvalue the reduction of `a`; the conclusion says the same of `f'`. The first item carries the
hypothesis `f ≢ 0 (mod λ')` of Théorème 6.7 from `f` to `f'`.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §6.8, p. 522 (the congruence on `ε(p) p^(k-1)` "entraîne la première pourvu que f ≡ f′ (mod λ′)"), with §6.6, (6.6.1) and Théorème 6.7, p. 521, and (1.6.1), p. 509.
