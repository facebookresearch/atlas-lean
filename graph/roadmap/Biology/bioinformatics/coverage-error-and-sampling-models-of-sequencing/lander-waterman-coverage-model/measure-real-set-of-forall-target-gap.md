# Specified reads that are target reads followed by gaps

For `0 < a` and a set `J` of
`k` reads, the probability that every read of `J` is a target read followed by a gap among the
target reads is $p^k m^{k - 1} (p m + 1 - p)^{N - k}$ with $m = \max(1 - k a, 0)$: for
$k a \le 1$ this is $p^k (1 - k a)^{k - 1} (1 - p k a)^{N - k}$. For `J = ∅` it is `1`.
