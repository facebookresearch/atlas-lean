# Phylo Tree

A rooted binary phylogenetic tree on the taxa `Fin n`, as a planar tree: `leaf i`
is taxon `i`, and `node l r` joins the clades `l` and `r` under their parent. The
source's root `ρ` (of out-degree one) is the implicit parent of the top node; every
`node` below it has out-degree two. Trees are unordered in the source; the planar
representative affects neither the OLA vectors nor the rSPR distance.
