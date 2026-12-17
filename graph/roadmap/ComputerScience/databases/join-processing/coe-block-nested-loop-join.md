# Block nested-loop join computes the occurrence join (bag semantics), for every partition of the inputs into blocks

**Block nested-loop join computes the occurrence join (bag semantics), for every partition
of the inputs into blocks.** For all lists of blocks `rs` and `ss`, the multiset of output
tuples is the occurrence join of the concatenated inputs `rs.flatten` and `ss.flatten`. No
hypothesis on block sizes is needed. Needs `[Fintype A]` and `[DecidableEq D]`.
