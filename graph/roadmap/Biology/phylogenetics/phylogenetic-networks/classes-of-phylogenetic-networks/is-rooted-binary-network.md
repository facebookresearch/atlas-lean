# Is Rooted Binary Network

A finite rooted binary phylogenetic network with bijective taxon labels on its leaves.
For one taxon all vertices coincide with the root, which is also the labelled leaf.
For at least two taxa the root has degrees `0/2`, leaves have degrees `1/0`, and other
vertices have degrees `1/2` or `2/1`. Adjacency is a relation, so parallel arcs are absent.
This includes the singleton case excluded by the multigraph model in `TreeOfBlobs`.
