# Semidirected Network

A **semidirected network**: a multigraph in which some edges carry a direction, `IsArc e x y`
saying that the edge `e` is directed from `x` to `y`. No edge carries both directions, so no loop
is directed. The structure records only a partial orientation of a multigraph, which need not come
from a phylogenetic network; `RootedBinaryNetwork.semidirected` builds the one of a network.
