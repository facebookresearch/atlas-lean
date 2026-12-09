# Interval Adjacency Graph

An interval-adjacency graph `G = (V, E_I ∪ E_R ∪ E_A)` on the ends `V` of the intervals `ι`
(Oesper et al., Methods). Every interval `j` has its interval edge `e_I(j) = (s_j, t_j)`. Each
reference edge `r : κ` joins `t_{refPrev r}` to `s_{refNext r}`: interval `refNext r` follows
interval `refPrev r` on a reference chromosome; an end lies on at most one reference edge, so
`refPrev` and `refNext` are injective. Each variant edge `a : α` joins two distinct interval ends,
`variantEdge a`.

## Sources

- L. Oesper, A. Ritz, S. J. Aerni, R. Drebin, B. J. Raphael, Reconstructing cancer genomes from paired-end sequencing data, BMC Bioinformatics 13 (Suppl 6), S10 (2012), Methods, the interval-adjacency graph; <https://doi.org/10.1186/1471-2105-13-S6-S10>.
