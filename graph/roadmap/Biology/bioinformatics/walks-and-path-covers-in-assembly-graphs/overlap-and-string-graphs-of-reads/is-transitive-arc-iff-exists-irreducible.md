# Transitivity test

For a substring-free read set `R` and an arc `(r₁, r₂, |β|)` with
overlap `β` (`β` a prefix of `r₂`), the arc is transitive if and only if `r₁ = γαβ` and
`r₂ = βδη` for nonempty strings `α`, `γ`, `δ`, `η`, and the read `r₃ = αβδ` of `R` makes
`(r₃, r₂, |βδ|)` an irreducible arc with: for every `X ⊆ R_P(βδ)` containing `r₂`, `(r₃, r₂)`
lies in the arc-set `ARC(α, αβδ, X)` (which is then nonempty), and every correct arc-set
`ARC(α, αβδ, X)` with `X ⊆ R_P(βδ)` has `r₂ ∈ X`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3, Lemma 2.
