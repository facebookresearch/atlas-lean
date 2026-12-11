# Reaching definitions as the union over all paths

On a control-flow graph with finitely
many nodes, all reachable from the entry, the result of reaching definitions analysis at a node
`v` is the least upper bound, that is the union, of the values of all finite paths from the entry
to `v`, where a path applies the gen and kill transfer functions of all its nodes, the entry
included, to the empty set. This is the meet-over-all-paths solution of the analysis, as its
transfer functions preserve unions. (Myers, *Reaching definitions and SSA*.)
