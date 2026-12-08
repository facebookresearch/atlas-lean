# Forbidden Pattern

A `3 × 2` array of states in `{0, …, k + 1}`, read row by row as `(a, b), (c, d), (e, f)`,
is forbidden when it has one of the forms `(i₁ 0; 0 j₁; i₁' j₁')`, `(i₁ j₁''; 0 j₂; i₁' j₂)`,
`(i₂ 0; i₁'' j₁; i₂ j₁')` or `(i₂ j₁''; i₁'' j₂; i₂ j₂)`, where `i₁, i₁', j₁, j₁' ∈ {1, …, k + 1}`,
`i₂, j₂ ∈ {2, …, k + 1}`, `i₁'' ∈ {1, …, k + 1} \ {i₂}` and `j₁'' ∈ {1, …, k + 1} \ {j₂}`.
