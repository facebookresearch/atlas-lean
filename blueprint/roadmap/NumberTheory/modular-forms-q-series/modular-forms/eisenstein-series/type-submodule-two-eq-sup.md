# The weight-two Eisenstein basis: spanning

**The weight-two Eisenstein basis: spanning** (Diamond–Shurman, Theorem 4.6.2, in weight
two). Let `N ≥ 1` and let `χ` be a Dirichlet character modulo `N`. The space
`typeSubmodule N 2 χ` of modular forms of weight two for `Γ₁(N)` with nebentypus `χ` is the sum
of its cusp forms, of the span of the forms `eisensteinTwoCharacter T` over the triples `T` of
`CharacterTriple N χ` with `(u, v) ≠ (1, 1)`, and of the span of the forms
`eisensteinTwoTrivial N ht` over the `t ∣ N` with `1 < t`, the latter only when `χ = 1` (for
`χ ≠ 1` the index type `{t // 1 < t ∧ t ∣ N ∧ χ = 1}` is empty). For odd `χ` all these spaces are
zero (`ModularForm.typeSubmodule_eq_bot_of_ne`).
