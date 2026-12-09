# Hire the first record at or after the cutoff, if one exists

With threshold `t` (1-based),
hire the first candidate at position $\ge t$ that is best so far (largest rank among all arrivals
through the current one), or hire nobody if there is none. The rule is deterministic: it ignores the
random seed.

## Sources

- Dütting et al., *Secretaries with Advice*, arXiv:2011.06726v1, §4 (source cutoffs from 1 to $n$).
