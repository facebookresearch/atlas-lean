# LAsearch for a PSSM

For a PSSM `M` of length `m`, a threshold `th` and a text `S`,
LAsearch runs the lookahead scan on the window `S[j..j+m-1]` at each position
`j ∈ [0, |S| - m]` in increasing order (there is none when `|S| < m`) and reports `j` when
the scan evaluates all `m` positions without a miss. The lookahead scan of a window evaluates
its positions `d = 0, 1, …` in order, each at one unit of cost (a matrix lookup, an addition and
a comparison), and stops after the first position `d` with `pfxsc_d < th_d`. LAsearch returns
the reported positions in increasing order, with cost the total number of positions evaluated.

## Sources

- M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section "PSSMs and lookahead scoring: LAsearch", <https://doi.org/10.1186/1471-2105-7-389>.
