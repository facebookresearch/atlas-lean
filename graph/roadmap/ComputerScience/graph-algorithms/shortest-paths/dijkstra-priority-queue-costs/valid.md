# Valid

A queue representation implements the calls used by Dijkstra. `key q v = none` means that
`v` is absent; `some ⊤` means that it is present with an infinite key. Insertion of an absent
vertex succeeds and updates its key only. A nonempty queue returns and removes a vertex with
minimum key, allowing any tie breaking. A valid strict decrease succeeds and affects only the
chosen vertex. No guarantee is needed for invalid calls that this client never makes.
