# Skip table of an enhanced suffix array

For a text `S` of length `n` and a rank `i` of
its suffix array, `skp[i]` is the first rank `j` with `i < j < n` and `lcp[j] < lcp[i]`, or `n`
if there is none; here `lcp[0] = 0` and, for `0 < j < n`, `lcp[j]` is the length of the longest
common prefix of the suffixes of `S` at ranks `j - 1` and `j` of the suffix array (an entry of
`lcpArray S`).

## Sources

- M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section "PSSM searching using enhanced suffix arrays: ESAsearch", table `skp`, adapted to a suffix array without a sentinel, <https://doi.org/10.1186/1471-2105-7-389>.
