# The four-clause gadget

For a constraint `x₁ ⊕ x₂ ⊕ x₃ = b`, the gadget
is the four 3-clauses, one per violating assignment, each negating that
assignment's bits:
`(x₁ ∨ x₂ ∨ x₃ᵇ) ∧ (x₁ ∨ ¬x₂ ∨ ¬x₃ᵇ) ∧ (¬x₁ ∨ x₂ ∨ ¬x₃ᵇ) ∧ (¬x₁ ∨ ¬x₂ ∨ x₃ᵇ)`,
where `x₃ᵇ` is `x₃` if `b` is true and `¬x₃` otherwise.
