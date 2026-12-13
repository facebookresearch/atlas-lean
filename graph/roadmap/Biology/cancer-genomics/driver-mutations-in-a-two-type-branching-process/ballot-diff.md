# Ballot difference

`ballotDiff m i = binom(m, i) - binom(m, i - 1)` as a real number,
with the convention `binom(m, -1) = 0`, so `ballotDiff m 0 = 1`.

## Sources

- A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99, 20140654; preprint arXiv:1311.5769, Theorem 2.1.
