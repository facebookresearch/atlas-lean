# Unsafe unitigs under incomplete coverage (Theorem 1)

Let `1 ≤ k`, let `𝒮` be a finite set
of strings (for error-free reads, the sequenced segments) and let `w = (x₀, …, x_m)` be a unitig of
`G_basic(sp_k(𝒮))`, where `sp_k(𝒮)` is `DeBruijnJunctions.vertices 𝒮 k` (`IsUnitig (vertices 𝒮 k)
w`). Then `w` is unsafe (`IsUnsafe 𝒮 w`: `spell w` is a substring of no `S ∈ 𝒮`) iff every `S ∈ 𝒮`
satisfies one of the four cases `UnsafeCase k w S`: `S` has no `k`-mer of `w`; `occ_S(pre_k(S)) = 1`
and `pre_k(S) = xᵢ` with `1 ≤ i ≤ m`; `occ_S(suf_k(S)) = 1` and `suf_k(S) = xⱼ` with `0 ≤ j ≤ m -
1`; or `occ_S(pre_k(S)) = occ_S(suf_k(S)) = 2`, `pre_k(S) = xᵢ` and `suf_k(S) = xⱼ` with `1 ≤ i ≤ j
≤ m - 1`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs), Theorem 1, and Supplemental Material, Appendix A.
