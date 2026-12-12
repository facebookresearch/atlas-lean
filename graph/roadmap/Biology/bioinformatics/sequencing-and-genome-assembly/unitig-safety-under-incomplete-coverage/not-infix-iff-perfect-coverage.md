# Perfect coverage (Corollary 1)

Let `1 ≤ k`, let `X` be a string and let `w = (x₀, …, x_m)`
be a unitig of `G_basic(sp_k(X))`, where `sp_k(X)` is `DeBruijnJunctions.vertices {X} k` (`IsUnitig
(vertices {X} k) w`). Then `spell w` is not a substring of `X` iff either `occ_X(pre_k(X)) =
occ_X(suf_k(X)) = 1`, `pre_k(X) = xᵢ` and `suf_k(X) = x_{i-1}` for some `1 ≤ i ≤ m`, or
`occ_X(pre_k(X)) = occ_X(suf_k(X)) = 2`, `pre_k(X) = xᵢ` and `suf_k(X) = xⱼ` for some `0 < i ≤ j <
m`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs), Corollary 1, and Supplemental Material, Appendix A.
