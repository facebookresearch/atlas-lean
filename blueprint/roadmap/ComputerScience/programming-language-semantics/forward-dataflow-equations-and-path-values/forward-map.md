# Forward dataflow equation map

On a finite control-flow graph in which every node is
reachable from `s`, send a vector `x` to the vector whose entry is `f s ι` and whose component
at any other node `n` is `f n` applied to the nonempty join of `x p` over predecessors `p`.
The componentwise vector map is monotone because the transfers `f n` are monotone.
