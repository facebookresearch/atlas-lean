# Unified Access Charge

With `n` keys, the first request contributes `log₂(n + 2)`; the request at a later
position `i` contributes the minimum, over earlier request positions `j`, of
`log₂(w + |x_j − x_i| + 2)`, where `w` is the number of distinct keys requested strictly
between positions `j` and `i` and `|x_j − x_i|` is the distance between the requested keys in
key rank.
