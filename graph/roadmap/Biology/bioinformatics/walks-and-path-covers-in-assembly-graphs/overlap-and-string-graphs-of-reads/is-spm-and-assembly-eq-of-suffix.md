# The transitive arc's detour spells the same string

For a substring-free read set, if the
arc `(r₂, r₃, ℓ')` makes the arc `(r₁, r₃, ℓ)` transitive (`(r₂, ℓ') ≠ (r₁, ℓ)` and the left
extension of `(r₂, r₃, ℓ')` is a suffix of that of `(r₁, r₃, ℓ)`), then `(r₁, r₂, |r₂| - ℓ' + ℓ)`
is an arc and the path `r₁ → r₂ → r₃` spells the assembly `r₁ rx₁₂ rx₂₃` (with right extensions
`rx = t.drop ℓ`) equal to the assembly `r₁ rx₁₃` of the arc.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2 (assembly strings of paths and redundant arcs).
