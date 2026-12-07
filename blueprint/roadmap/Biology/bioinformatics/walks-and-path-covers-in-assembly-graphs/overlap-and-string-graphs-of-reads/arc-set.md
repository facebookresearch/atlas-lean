# Arc-set

For strings `α`, `β` and a set `X` of reads, `arcSet R α β X` is the arc-set
`ARC(α, αβ, X)`: the pairs `(r₁, r₂)` with `r₁ ∈ R`, `αβ` a suffix of `r₁`, `β` a prefix of `r₂`
and `r₂ ∈ X`. The source requires `β ≠ []` and `X ⊆ R_P(β)`; `α` is the extension, `β` the
overlap and `X` the destination set of the arc-set.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3, Definition 1.
