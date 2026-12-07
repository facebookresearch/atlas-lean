# The four cases of the unsafe-unitig theorem

For a walk `w = (x₀, …, x_m)` and a string `S`
with `pre_k(S) = S.take k`, `suf_k(S) = S.drop (S.length - k)` and occurrence counts `occ S`, one
of: (1) no `xᵢ` is a `k`-mer of `S` (an entry of `kmers k S`); (2) `occ_S(pre_k(S)) = 1` and
`pre_k(S) = xᵢ` for some `1 ≤ i ≤ m`; (3) `occ_S(suf_k(S)) = 1` and `suf_k(S) = xⱼ` for some `0 ≤ j
≤ m - 1`; (4) `occ_S(pre_k(S)) = occ_S(suf_k(S)) = 2` and `pre_k(S) = xᵢ`, `suf_k(S) = xⱼ` for some
`1 ≤ i ≤ j ≤ m - 1`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs), Theorem 1.
