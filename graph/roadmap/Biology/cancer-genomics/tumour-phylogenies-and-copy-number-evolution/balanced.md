# Copy-number balance (1)

A multiplicity `μ : E → ℕ` is balanced outside `T` if at every
vertex `v ∉ T` the multiplicity of the interval edge `e_I(v)` equals the multiplicity of the
reference edge at `v` (zero when `v` has none; there is at most one, see
`card_reference_at_le_one`) plus the multiplicities of the variant edges at `v`:
`μ(e_I(v)) = μ(e_R(v)) + ∑_{a ∈ E_A(v)} μ(a)`.

## Sources

- L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Eq. (1); <https://doi.org/10.1186/1471-2105-13-S6-S10>.
