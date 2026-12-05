# Value along a path

For a sequence of nodes `ss` and length `k`, apply the transfers
at `ss 0, …, ss k` in that order to the initial value `ι`. In particular the zero-edge
path has value `f (ss 0) ι`. This fold does not itself check that each pair of consecutive
nodes is an edge.
