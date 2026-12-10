# SAT reduces to k-Flow Weight Assignment

There is a polynomial-time many-one reduction from
SAT (`Cslib.CookLevin.satDec`) to the k-Flow Weight Assignment problem `kfwaDec` that preserves the
answer on every bitstring.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Theorem 16, by a reduction from Exact 3-Hitting Set, which is NP-hard by T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM Symposium on Theory of Computing (1978), 216–226.
