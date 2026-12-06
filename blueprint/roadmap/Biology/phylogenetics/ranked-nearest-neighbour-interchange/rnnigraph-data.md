# RNNIGraph Data

The RNNI graph data over ranked trees on `n` leaves: the graph whose edges are the rank
and NNI moves, the edge weights (`ρ` for rank moves, `1` for NNI moves) and the RNNI
distance (least total walk weight), with the source's background facts that the graph is
connected and that there are `(n - 1)! * n! / 2 ^ (n - 1)` ranked trees.
