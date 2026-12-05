# Induced class function by right coset representatives

Let `G` be a finite group, `H` a
subgroup, `k` a field in which the order of `H` is invertible (the instance argument
`[NeZero (Nat.card H : k)]`), and `ψ : H → k` a class function on `H`. Extend `ψ` by zero
to `φ : G → k`. For every choice of representatives `s σ ∈ σ` of the right cosets `σ = H x` of
`H` in `G` and every `g ∈ G`, the induced function `ClassFunction.induced H φ` takes at `g` the
value `∑ σ, ψ (s σ * g * (s σ)⁻¹)`, the sum over the cosets `σ` with
`s σ * g * (s σ)⁻¹ ∈ H`.

## Sources

- P. Etingof et al., Introduction to representation theory, January 10, 2011, https://math.mit.edu/~etingof/replect.pdf, Theorem 4.32 and the Remark after it, p. 55, for characters; V. Serganova, Representation theory lecture notes, week 4 (September 27, 2005), https://math.berkeley.edu/~serganov/math252/notes4.pdf, Lemma 2.2 and the definition of $\mathrm{Ind}_H^G$ on class functions after Theorem 2.4, for class functions, with representatives `r` of the left cosets `r H` (so `r⁻¹` represents the right coset `H r⁻¹`).
