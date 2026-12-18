# p-value threshold of an integer PSSM

For an integer-valued PSSM `Z` of length `m` over
a finite nonempty alphabet, letter weights `q` and a p-value `π`, the threshold is found by
stepping down from `t = sc_max(Z) + 1`: while `t > sc_min(Z)` and the total mass of the
restricted score distribution of `Z` for the threshold `t - 1` is at most `π`, it replaces `t` by
`t - 1`. Here `sc_min(Z)` and `sc_max(Z)` are the sums of the column minima and of the column
maxima of `Z`.

## Sources

- M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, the definition of `T_minP(π, M)` and section "Restricted probability computation", adapted: it recomputes the restricted distribution for each threshold instead of keeping the buffers of LazyDistrib, <https://doi.org/10.1186/1471-2105-7-389>.
