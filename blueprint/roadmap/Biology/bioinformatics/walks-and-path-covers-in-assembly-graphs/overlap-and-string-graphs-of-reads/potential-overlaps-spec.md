# The overlap phase: one step per potential overlap, at most `n (m - 1)` of them

Let `rs` be
a list of `n` reads without repetitions forming a substring-free set `R`, `Γ` a list without
repetitions of letters containing every letter of every read, `m` a bound on the read lengths, and
`Q` string queries that answer faithfully for `rs` (`IsFaithful`). Then Algorithm 1 processes
every potential overlap of `R` exactly once and nothing else (one step of `2 |Γ| + 1` queries
each), and there are at most `n (m - 1)` potential overlaps, since each is a nonempty proper suffix
of a read.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3 (analysis of Algorithm 1) and Section 4 (its `O(nm)` time).
