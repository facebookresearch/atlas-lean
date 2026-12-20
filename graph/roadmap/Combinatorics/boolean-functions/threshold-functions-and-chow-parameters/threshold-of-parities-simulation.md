# Replacing the parity layer by threshold gates

A real threshold score using $s$
parities of $n$ input signs can be written as an offset plus a weighted sum of $sn$ Boolean
threshold gates with outputs in $\{0,1\}$. The gates for a parity ask whether its number of
negative inputs reaches each cutoff from one to $n$. The replacement preserves the real score
before the final sign.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 5.12(a–b), p. 135, asks for a threshold-of-thresholds simulation using at most $2ns$ gates. The score-preserving identity with $sn$ zero-one lower gates and an offset is proved here.
