# To Multi Pair

Choose compatible factors for a pair of second-order tensors. The sole matched-mode GSVD
and the row GSVD are both transported from the *same* matrix GSVD: each has the frames
$U_i$, weights $\sigma_i$ and right factor $V$ of `g`, with columns relabeled by
$a\mapsto a(\ast)$ in the row GSVD and rows by $(k,r)\mapsto k$ in the matched-mode GSVD. An
arbitrary `MultiPair` need not make this choice, in particular in a repeated-ratio block.
