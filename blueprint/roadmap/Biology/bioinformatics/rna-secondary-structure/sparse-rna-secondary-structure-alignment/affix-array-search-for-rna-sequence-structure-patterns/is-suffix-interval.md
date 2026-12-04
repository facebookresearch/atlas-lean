# Suffix-interval

`l`-`[i..j]` is a suffix-interval of `t` when `i ≤ j` are ranks of `t`,
the LCP values just outside `[i..j]` are below `l` (no constraint at either edge of the
table), and every LCP value strictly inside is at least `l`. Here `(lcpArray t)[k-1]` is the
source's `lcp[k]`, the LCP length of the suffixes at ranks `k - 1` and `k`.
