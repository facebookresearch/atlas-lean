# List Size

The degree-capped list size of vertex `v`: `min(deg(v) + 1, ⌈40 n ln(n) / r⌉)`, where `n` is
the number of vertices, `deg(v)` is the degree of `v` in `G`, and `r = (π v).val + 1` is the
one-based rank of `v`.
