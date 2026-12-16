# Theorem 1 (multi-state sum condition)

Let `T` be a complete perfect phylogeny tree and
`F` a tensor whose entries over the states of each character sum to `1` in each sample (as for
a frequency tensor). Then `T` generates `F` — some usage matrix `U` has `F = U B` — if and only
if the multi-state sum condition `f⁺_p(D_v) - ∑_{w ∈ δ(v)} f⁺_p(D_w) ≥ 0` holds for every sample
`p` and vertex `v`; the usage matrix is then the usage formula (`eq_usage_of_generatedBy_of_sum`).

## Sources

- arXiv:1604.02605, Section 3.2, Theorem 1 (proof in Supplementary Section A.3).
