# Is Network

`N` is a phylogenetic network on the taxa `N.taxa` (van Iersel, Janssen, Jones and Murakami
2022, Definition 1): its graph is acyclic and every arc joins two vertices of `N.vertices`; `N.root`
is a vertex with indegree 0 and outdegree 1; every other vertex is a tree node (indegree 1,
outdegree at least 2), a reticulation (indegree at least 2, outdegree 1) or a leaf (indegree 1,
outdegree 0); exactly the leaves carry a label, every label lies in `N.taxa`, and each taxon labels
exactly one vertex, so `label` is a bijection between the leaves and `N.taxa`. Degrees are counted
in the graph on the finite type `V`, which has no parallel arcs.
