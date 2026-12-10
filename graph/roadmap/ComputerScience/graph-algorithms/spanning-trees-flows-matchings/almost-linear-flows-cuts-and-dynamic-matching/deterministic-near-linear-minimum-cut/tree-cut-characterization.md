# Tree Cut characterization

In a finite connected undirected graph, a cut is determined up to complementation by
its crossing spanning-tree edges, and every nontrivial cut crosses at least one tree edge.
Every set of one or two tree edges determines exactly one cut up to complementation.
A representative is a component after deleting those edges, incident to every deleted edge:
for one edge this is a component of its deletion; for two edges this is the middle component.
`KRespects` and `IsMinimumTwoRespectingCutWeight` give the associated respect bound and
weighted optimization problem.

Finiteness and nonnegative real edge weights in the optimization definition follow the
finite weighted-graph setting of the sources. The valid multigraph state lists all vertices
and has exactly the graph's undirected edge support; repeated or reversed entries do not
change `IsCut`. No existence of a minimum is asserted for a graph with no nontrivial cuts.

## Sources

- David R. Karger, "Minimum Cuts in Near-Linear Time", JACM (2000), https://arxiv.org/abs/cs/9812007; Pawel Gawrychowski, Shay Mozes, and Oren Weimann, "Minimum Cut in O(m log^2 n) Time", ICALP (2020), https://arxiv.org/abs/1911.01145.
