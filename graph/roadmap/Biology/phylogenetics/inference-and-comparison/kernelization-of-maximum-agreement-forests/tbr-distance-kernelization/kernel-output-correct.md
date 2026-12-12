# Kernel Output Correct

For phylogenetic trees `T`, `T′` on `m` taxa and a parameter `k`, the output
`(decided, answer, m₁, T₁, T₁′, k₁)` is correct if either `decided` holds and `answer` is true
exactly when `d_TBR(T, T′) ≤ k`, or `decided` does not hold, `T₁` and `T₁′` are unrooted binary
phylogenetic trees on `m₁` taxa, `k₁ ≤ k`, `d_TBR(T, T′) ≤ k` exactly when
`d_TBR(T₁, T₁′) ≤ k₁`, and `m₁ ≤ 9k − 8`, with subtraction truncated at zero. Unused components
impose no conditions.
