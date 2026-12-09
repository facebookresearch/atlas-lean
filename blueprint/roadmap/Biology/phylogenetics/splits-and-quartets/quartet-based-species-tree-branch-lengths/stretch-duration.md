# Stretch Duration

Duration of stretch `i` of one population started with `m` lineages, the period after its
`i`-th merger while `m - i` lineages remain. For a population of finite coalescent-unit
length `t`, the stretch is cut at `t`: for `i < m - 1` it is the part of that period
before `t`, and for `i ≥ m - 1` it is the time from the `i`-th merger to `t`, or `0` if
that is negative. For the root population it is the holding time with `m - i` lineages,
clipped at `0`, for `i < m - 1`, and `0` otherwise.
