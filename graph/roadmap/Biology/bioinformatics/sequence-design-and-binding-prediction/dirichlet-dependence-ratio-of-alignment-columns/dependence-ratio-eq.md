# Gamma-function formula for the dependence ratio

For all real `λ`, `λ'` and alignment
columns with `n` gap-free sequences over an alphabet of `q = |A|` residues, the dependence ratio
is `P(D_ij) / (P(D_i) P(D_j))` with
`P(D_i) = Γ(q λ) / Γ(n + q λ) · ∏_a Γ(n^i_a + λ) / Γ(λ)` and
`P(D_ij) = Γ(q² λ') / Γ(n + q² λ') · ∏_{ab} Γ(n^{ij}_{ab} + λ') / Γ(λ')`, and `P(D_j)` like
`P(D_i)`, where `n^i_a`, `n^j_b` and `n^{ij}_{ab}` are `firstCount`, `secondCount` and
`pairCount`.

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", equations (2), (3) and (4) with `q = 20`.
