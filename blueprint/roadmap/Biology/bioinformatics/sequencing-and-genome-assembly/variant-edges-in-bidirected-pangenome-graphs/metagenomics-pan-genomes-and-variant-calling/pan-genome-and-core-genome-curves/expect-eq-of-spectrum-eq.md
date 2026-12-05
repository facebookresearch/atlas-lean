# The expected curves depend only on the gene family frequency spectrum

Take two
collections of genomes and gene families, with presence relations `R` and `R'`, having the same
number `n` of genomes and the same gene family frequency spectrum `(#{f | m_f = j})_{j = 1, …, n}`,
where `m_f` is the number of genomes containing a member of family `f`. Then for every `k ≥ 1`
a uniformly random `k`-element set `A` of genomes has the same expected pan-genome size
`𝔼 pan(A)` for both, and the same expected core-genome size `𝔼 core(A)`. Here `pan(A)` and
`core(A)` count the families present in at least one and in every genome of `A`, and the
expectation is the average over the subsets of size `k`; for `k > n`, where there are none, both
averages are `0`. The spectrum leaves out the families present in no genome, which add nothing
to either expectation when `k ≥ 1`.

The pan- and core-genome sizes are those of N. M. Chaudhari, V. K. Gupta and C. Dutta, *BPGA: an
ultra-fast pan-genome analysis pipeline*, Scientific Reports 6 (2016), 24373, Methods,
“Pan-genome profile analysis”.
