# Bottom Up

One bottom-up scan of a support tree, with `inside v` read as membership of `v` in the starting
tree and `w v` as its weight. Each subtree returns two scored paths, `down` and `best`. An empty
slot returns score 0 and the empty path for both. At a node `v` with `inside v` false, `down` is
`v` followed by the `down` path of the child whose `down` score is larger (the left one on ties),
with score `w v` plus that child's score, and `best` is `down`. At a node `v` with `inside v` true,
`down` is the empty path with score 0, and `best` is the `best` of the child whose `best` score is
larger (the left one on ties). Children are processed once before their parent; paths use shared
immutable tails; `inside` and `w` are precomputed tables with constant-time access.
