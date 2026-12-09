# Is Network

`N` is a network on the taxa `0, …, n-1`. Its root, its labels and the endpoints of its
arcs are vertices below `N.vertices`; no arc is listed twice; its `n` labels are distinct; it
has no directed cycle; and every vertex below `N.vertices` is reachable from the root. If
`n = 1`, it is the single vertex `N.root`, with no arcs, carrying the taxon `0`. Otherwise the
root carries no taxon and has indegree `0` and outdegree `2`, each labelled vertex has
indegree `1` and outdegree `0`, and every other vertex below `N.vertices` has indegree `1` and
outdegree `2`, or indegree at least `2` and outdegree `1`. These are the phylogenetic networks
of Section 2.1 of the source.
