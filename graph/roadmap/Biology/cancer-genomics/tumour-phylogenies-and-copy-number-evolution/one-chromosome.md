# One Chromosome

The interval-adjacency graph of one reference chromosome `I_1 ⋯ I_n` with `n = m + 1`
intervals. Interval `I_{j+1}` is the index `j : Fin (m + 1)`, with ends `IntervalEnd.s j` and
`IntervalEnd.t j`; the reference edge `j : Fin m` joins `IntervalEnd.t j` to `IntervalEnd.s (j + 1)`
(the source's `(t_{j+1}, s_{j+2})`); the variant edges are `variantEdge`, each joining two distinct
ends. Its telomeric vertices are `{s_1, t_n} = {IntervalEnd.s 0, IntervalEnd.t (Fin.last m)}`
(`oneChromosomeTelomeres`).
