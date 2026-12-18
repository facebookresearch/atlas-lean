# Constraints

The combined right-hand sides of the dataflow equations: given a value at every node, the value
at node `v` is the transfer function of `v` applied to the intersection of the values at the
predecessors of `v`, the whole universe of program expressions when `v` has none.
