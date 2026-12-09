# A string's walk follows a unitig backward (Lemma A.1 (ii))

Let `w = (x₀, …, x_m)` be a
unitig of `G_basic(K)` and `S` a string whose `k`-mers lie in `K`, with walk `g = kmers k S`. If
`g_t = xᵢ`, then `g_{t-s} = x_{i-s}` for every `s ≤ t` with `s ≤ i`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Supplemental Material, Appendix A, Lemma A.1 (ii), stated here with the bound `s ≤ t` in place of the hypothesis on `pre_k(S)`.
