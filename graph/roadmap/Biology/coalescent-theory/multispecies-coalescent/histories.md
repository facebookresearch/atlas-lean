# Histories

The **coalescent histories** (Degnan and Salter 2005; Wu 2016) of the gene tree `g` in the
species tree `T`, where the sampled lineage `a` comes from the species `pop a`: the assignments of a
branch of `T`, named by its cluster, to each coalescence (internal node) of `g`, such that each
child of a coalescence sits on the branch of that coalescence or below it (`loc ⊆`). For a sampled
lineage this says that its species is below the branch of the coalescence; when each species
labels at most one leaf of `T`, inclusion of clusters is descent of branches, so these are the
assignments in which every coalescence happens on a branch ancestral to the lineages it joins,
compatibly with the order of the coalescences in `g`. A gene tree sampling a species outside `T`
has no history.
