# Substring versus subwalk

Let `1 ≤ k` and let `w` be a nonempty list of words of length `k`
in which each word `x` and the next word `y` overlap in `k - 1` letters, `x.tail = y.dropLast`. Then
`spell w` is a substring of a string `S` iff `w` is a contiguous sublist of the walk `kmers k S` of
the `k`-mers of `S`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs: w is unsafe iff it is not a subwalk of a walk that corresponds to a string in 𝒮).
