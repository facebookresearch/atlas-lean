# Unsafe unitigs, one string at a time

Let `1 ≤ k`, let `K` be a finite set of words of
length `k`, let `w = (x₀, …, x_m)` be a unitig of `G_basic(K)` (`IsUnitig K w`), and let `S` be a
string whose `k`-mers all lie in `K`. Then `spell w` is not a substring of `S` iff `S` satisfies one
of the four cases `UnsafeCase k w S`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Theorem 1 and its proof in Supplemental Material, Appendix A, which treats each segment separately.
