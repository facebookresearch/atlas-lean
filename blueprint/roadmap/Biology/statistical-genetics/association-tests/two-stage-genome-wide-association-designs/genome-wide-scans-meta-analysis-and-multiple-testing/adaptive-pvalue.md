# Adaptive PValue

The adaptive adjustment `(min(r_t, B) + 1) / (min(t, M) + 1)` on the prefix actually sampled,
where `t` is the adaptive stop and `r_t` is the number of the first `t` permutation minima that are
at most the observed minimum.
