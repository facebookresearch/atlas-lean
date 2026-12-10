# Periodic cycle

A walk `w = (x₀, …, xₙ)` is a simple periodic cycle when for some `i` with
`0 < i ≤ n - 1` the vertices `x₀, …, x_{i-1}` are pairwise distinct and `x_j = x_{j mod i}` for
every `j ≤ n`: the walk goes around the simple cycle `(x₀, …, x_i)`, `x_i = x₀`, and keeps on
looping around it, the last round possibly partial. The source's formal clause takes
`0 ≤ i ≤ n - 1` and asks that `x_{i+1}, …, x_n` repeat `x₀, …, x_i`; it is read here with the cycle
closing at `x_i = x₀`, so a walk that goes once around a cycle (`x_n = x₀`) is no periodic cycle and
can be a circular unitig, the kind that the source's Theorem 2 rules out by hypothesis. A walk that
is a periodic cycle here is one under the literal reading too (take `i - 1` there for `i` here), so
every unitig in the literal sense is a unitig here, and the characterizations of unsafe unitigs
(`isUnsafe_iff`, `not_infix_iff_perfectCoverage`) apply to it.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Preliminaries: Walks and unitigs in directed graphs).
