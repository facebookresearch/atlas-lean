# Clone state after `j` divisions

`cloneLaw 0` is the point mass at `some 1` (one
progenitor) and `cloneLaw (j + 1) = (cloneLaw j).bind cloneStep`. The state `some k` records a
clone of `j + 1` cells with `k` progenitors, and the state `none` records a clone that stopped
with fewer than `j + 1` cells.

## Sources

- A. Roshan, P. H. Jones and C. D. Greenman, "Exact, time-independent estimation of clone size distributions in normal and mutated cells", J. R. Soc. Interface 11 (2014), no. 99, 20140654; preprint arXiv:1311.5769, Section 2.
