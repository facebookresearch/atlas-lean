# Apex join

For a graph $G$ on $V$, the graph on $V$ together with one new vertex
`none` (the vertex type is `Option V`, with `some v` standing for $v$), in which `some v` and
`some w` are adjacent when $v$ and $w$ are adjacent in $G$, `none` is adjacent to every `some v`,
and `none` is not adjacent to itself.

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller and C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8 (2013), 8, section "NP-Hardness of Consistent-k-Paths", proof of Theorem 1 (the graph $H = (V \cup \{u\}, E \cup E')$).
