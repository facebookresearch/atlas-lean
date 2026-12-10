# Repeat Scan

Scan any list of edge lengths `ds`, starting with `r` qualifying edges carried from the
preceding chunk. An edge qualifies exactly when `0 < k` and its length is at least `k`. Return
the sum of `h + 1` for nonempty runs of `h` qualifying edges (including the carry), together with
`ds.length` visits. Both a low edge and end-of-input close a pending run. For a whole LCP array
start with `r = 0`; at `k = 0` no new edge qualifies.
