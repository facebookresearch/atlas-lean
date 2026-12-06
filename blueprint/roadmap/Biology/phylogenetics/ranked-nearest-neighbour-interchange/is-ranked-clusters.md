# Is Ranked Clusters

A cluster sequence `C` is the cluster representation of a ranked phylogenetic tree on
`n` leaves: leaves are labelled by `Fin n` and `C t` is the set of leaves below the internal
node of rank `t.val + 1`. Every cluster is the disjoint union of two nonempty blocks, each
a singleton leaf or an earlier cluster (children have strictly smaller rank than their
parent); clusters are laminar; distinct ranks give distinct clusters; and every cluster
sits below a cluster containing all leaves (the root).
