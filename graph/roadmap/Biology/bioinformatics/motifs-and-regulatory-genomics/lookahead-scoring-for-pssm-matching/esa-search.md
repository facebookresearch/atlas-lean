# ESAsearch for a PSSM

For a PSSM `M` of length `m`, a threshold `th` and a text `S` of
length `n` over a linearly ordered alphabet, ESAsearch visits ranks of the suffix array of `S`
(the starting positions of the nonempty suffixes, in lexicographic order of the suffixes),
from rank `0` until the rank reaches `n`. At a rank `i` whose suffix starts at a position
`p ≤ n - m`, it computes the first depth `k` whose prefix score of the window `S[p..p+m-1]`
misses its intermediate threshold, or `k = m` if none does: if `k = m` it reports `p` and goes
on at rank `i + 1`; otherwise it goes on at the rank reached from `i + 1` by replacing the
current rank `j` with `skp[j]` while `j < n` and `lcp[j] ≥ k + 1`. At a rank whose suffix
starts after `n - m` it goes on at rank `i + 1`. Here `skp` is the skip table, `lcp[0] = 0`,
and `lcp[j]`, for `0 < j < n`, is the length of the longest common prefix of the suffixes at
ranks `j - 1` and `j`. ESAsearch returns the reported positions in the order found.

## Sources

- M. Beckstette, R. Homann, R. Giegerich and S. Kurtz, *Fast index based algorithms and software for matching position specific scoring matrices*, BMC Bioinformatics 7 (2006), 389, section "PSSM searching using enhanced suffix arrays: ESAsearch" and Figures 3–4, adapted: it scores each visited window from depth `0` and does not skip after a match, <https://doi.org/10.1186/1471-2105-7-389>.
