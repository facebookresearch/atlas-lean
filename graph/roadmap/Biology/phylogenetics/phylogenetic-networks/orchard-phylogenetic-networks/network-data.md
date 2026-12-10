# Network Data

Raw data for a phylogenetic network: a finite set `vertices` of vertices drawn from an ambient
type `V`, a directed graph `graph` on `V` whose arcs run from parent to child (arcs form a relation,
so there are no parallel arcs), a distinguished vertex `root`, a finite set `taxa` of taxa in `X`,
and a partial labelling `label : V → Option X`. No condition relates these fields; `IsNetwork` says
when they form a phylogenetic network.
