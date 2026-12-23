# Restrict

Let `J` be a partially ordered index type with a bottom element and a successor
order, and let `j ≤ k` in `J`. Restricting a prefix state at `k` to the closed prefix
`Set.Iic j` retains the entire original smaller prefix and both maps. Restriction is
only along comparable indices; constructing a compatible family of states needs the
stronger assumptions of `coherentPrefixSection` (among them a well-founded linear
index order).
