# Dbg Graph

The **de Bruijn graph of length `k` of the strings `S`** (`0 < k`): its vertices `DbgVertex S k`
are labelled by themselves, and it has an edge from the window `S i[p, p + k)` to the window
`S i[p + 1, p + 1 + k)` for every string `S i` and every `p` with `p + k + 1 ≤ |S i|`.
