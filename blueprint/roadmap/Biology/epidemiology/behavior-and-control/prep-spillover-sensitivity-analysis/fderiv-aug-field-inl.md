# Derivative of the augmented field, infected entries

For parameters `P`, a group `k`, a
point `p ∈ nonemptyGroups`, a direction `w` and a group `j`, write `S_j = p.1 (Sum.inr j)`,
`λ_j = ∑_m P.contact j m * prevalence p.1 m`, `dλ_j = ∑_m P.contact j m * dPrevalence p.1 w.1 m`
and `c_j = 1 - (withPrep P k p.2).prep j`. Then the entry at `Sum.inl j` of the first component
of the derivative of `augField P k` at `p` applied to `w` is
`c_j * (dλ_j * S_j + λ_j * w.1 (Sum.inr j)) - (if j = k then 1 else 0) * w.2 * (λ_j * S_j)`
minus `(P.mu + P.delta j) * w.1 (Sum.inl j)`.
