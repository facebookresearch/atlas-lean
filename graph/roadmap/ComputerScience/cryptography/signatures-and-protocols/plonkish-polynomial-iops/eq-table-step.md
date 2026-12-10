# One layer of the equality table

Given the table for the first `k` coordinates
and the next coordinate `ri`, produce the table for `k + 1` coordinates by splitting
each entry `v` into `v * (1 - ri)` and `v * ri`.
