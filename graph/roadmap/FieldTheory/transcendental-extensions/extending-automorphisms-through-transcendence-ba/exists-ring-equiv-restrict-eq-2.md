# Automorphisms of `ℚ̄` extend to `ℂ`

Let `ℚ̄ = algebraicClosure ℚ ℂ` be the algebraic
closure of `ℚ` in `ℂ`. Every field automorphism `σ` of `ℚ̄` is the restriction of a field
automorphism `τ` of `ℂ`: `τ x = σ x` for every `x ∈ ℚ̄`. Consequently, if `σ` fixes every element
of a subset `K` of `ℚ̄` (for instance a subfield), so does `τ`.

This is `IsAlgClosed.exists_ringEquiv_restrict_eq` for the subfield `ℚ̄` of `ℂ`.

## Sources

- J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017), Chapter 12, proof of Theorem 12.8, p. 124, which uses a related extension between two possibly different subfields of `ℂ` ("there is an isomorphism $\mathbb{Q}[z] \to \mathbb{Q}[z']$ which can be extended to an automorphism of $\mathbb{C}$"); this theorem is the case of an automorphism of the one subfield `ℚ̄`, and its proof is standard.
