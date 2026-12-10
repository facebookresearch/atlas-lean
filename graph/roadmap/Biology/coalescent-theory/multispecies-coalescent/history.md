# History

A gene tree whose coalescences are each assigned a branch of the species tree, named by its
cluster: `leaf a` is the sampled lineage `a`, and `node b l r` is the coalescence of the lineages
of `l` and `r` on the branch `b`. The coalescent histories of a gene tree `g` are the trees of
this kind given by `histories`; their underlying gene tree (`History.geneTree`) is `g`.
