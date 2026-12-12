# Semidirected

The **semidirected unrooted network** `N⁻` (Baños 2019; Allman–Baños–Mitchell–Rhodes 2023,
Definition 5), obtained from the LSA network by undirecting its tree edges, keeping the
directions of its hybrid edges, and suppressing its root. Suppressing the root replaces it and
its two edges by a single edge (`none`) between its two children; when one of the two edges is a
hybrid edge, the new edge takes its direction, from the child along the tree edge to the hybrid
child. With a single taxon the LSA is its leaf (`RootedBinaryNetwork.lsa_eq_leaf`), which has no
child, so the LSA network is that leaf alone and there is nothing to suppress.
