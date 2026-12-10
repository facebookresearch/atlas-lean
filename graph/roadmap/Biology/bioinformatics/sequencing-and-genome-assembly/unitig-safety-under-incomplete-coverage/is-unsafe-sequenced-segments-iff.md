# Theorem 1 for the sequenced segments of error-free reads

Let `1 ≤ k`, let `X` be a genome,
let `R` be a finite set of read intervals `[r₁, r₂)` with `r₁ ≤ r₂ ≤ |X|`, and let `w` be a unitig
of the de Bruijn graph of the read `k`-mers, `G_basic(DeBruijnJunctions.vertices (R.image (window
X)) k)`. Then `w` is unsafe for the sequenced segments `𝒮 = sequencedSegments X R k` iff every `S ∈
𝒮` satisfies one of the four cases `UnsafeCase k w S`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs), Theorem 1.
