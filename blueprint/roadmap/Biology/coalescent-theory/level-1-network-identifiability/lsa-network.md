# Lsa Network

The underlying multigraph of the **LSA network** `N⊕` (Baños 2019; Allman–Baños–Mitchell–Rhodes
2023, Definition 5): the multigraph of the network left after deleting every node above the lowest
stable ancestor, that is, every node from which a directed path of positive length leads to it,
together with the edges at those nodes. `N⊕` itself is rooted at `N.lsa` and keeps the directions
of `N` (`N.src`, `N.tgt`).
