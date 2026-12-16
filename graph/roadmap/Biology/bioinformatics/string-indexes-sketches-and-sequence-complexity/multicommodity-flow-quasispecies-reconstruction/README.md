# Multicommodity-flow quasispecies reconstruction

- [Forked read graph and its covering program](forked-read-graph-and-its-covering-program/README.md)

## Amplicons and the read graph

- [Amplicon](amplicon.md)
- [Overlapping set of amplicons](is-overlapping.md)
- [Overlap length](overlap-length.md)
- [Consistent reads](precedes.md)
- [Read-graph vertices](read-vertex.md)
- [Read-graph vertices as an option type](equiv-option.md)
- [Amplicon of a vertex](amplicon-2.md)
- [Read graph](read-graph.md)
- [Read arcs](read-graph-adj-read-read.md)
- [Stage of a vertex](stage.md)
- [Arcs of the read graph join consecutive stages](read-graph-stage.md)
- [The read graph is acyclic](read-graph-is-acyclic.md)

## Read frequencies

- [Read frequency](read-frequency.md)
- [Read frequencies are nonnegative](read-frequency-nonneg.md)
- [Read frequencies are at most one](read-frequency-le-one.md)
- [Read frequencies add up to one](sum-read-frequency.md)
- [Vertex weight](weight.md)

## Variants as source–sink paths

- [Window of a word](window.md)
- [Path of a variant](variant-path.md)
- [Windows of consecutive amplicons agree](overlap-match-window.md)
- [A variant is a source–sink path](is-path-between-variant-path.md)

## Bipartite cliques of consistent reads

- [Overlap words](block-keys.md)
- [Membership in the overlap words](mem-block-keys.md)
- [Membership in a block](in-block.md)
- [Block of an overlap word](block.md)
- [Blocks of a stage](blocks.md)
- [Bipartite clique](is-bipartite-clique.md)
- [Partition of a stage's arcs into bipartite cliques](is-biclique-partition.md)
- [Reads of the first amplicon in a block](mem-block-left.md)
- [Reads of the second amplicon in a block](mem-block-right.md)
- [Blocks lie in two consecutive stages](amplicon-of-mem-block.md)
- [Blocks are complete](read-graph-adj-of-mem-block.md)
- [Blocks are bipartite cliques](is-bipartite-clique-block.md)
- [A vertex lies in one block of a stage](eq-of-mem-block.md)
- [Lemma: consistency partitions the arcs into bipartite cliques](is-biclique-partition-blocks.md)

## The forked read graph

- [Forked-graph vertices](forked-vertex.md)
- [Forked-graph vertices as a sum type](equiv-sum.md)
- [Forked read graph](forked-graph.md)
- [Stage of a forked-graph vertex](stage-2.md)
- [Erasing a fork](to-base.md)
- [Erasing the forks of a vertex list](erase-forks.md)
- [Demands of the forked graph](forked-demand.md)
- [Arcs of the forked graph join consecutive stages](forked-graph-stage.md)
- [The forked graph has `2 m + 1` stages](stage-le.md)
- [The forked graph is acyclic](forked-graph-is-acyclic.md)
- [No arc enters the source](not-forked-graph-adj-source.md)
- [No arc leaves the sink](not-forked-graph-adj-sink.md)
- [Arcs out of a fork](forked-graph-adj-fork-iff.md)

## Paths of the forked graph

- [The forked graph has the same source–sink paths](bij-on-erase-forks.md)

## Arc counts of a clique and its fork

- [A fork has one incoming arc per read of the first amplicon](card-forked-graph-into-fork.md)
- [A fork has one outgoing arc per read of the second amplicon](card-forked-graph-out-of-fork.md)
- [A clique has `p q` arcs](card-read-graph-adj-block.md)

## The covering program

- [Arcs of a digraph](arc.md)
- [Inflow](inflow.md)
- [Outflow](outflow.md)
- [Feasible solution of the covering program](is-covering.md)
- [Objective of the covering program](cover-cost.md)
- [Optimal solution of the covering program](is-optimal-covering.md)
- [Estimated variant frequency](variant-frequency.md)
- [Flow along a vertex list](path-flow.md)
- [A path flow leaves the source with its value](outflow-path-flow-source.md)
- [Weighted paths solve the covering program](is-covering-path-flow.md)
- [The cost of weighted paths is their total weight](cover-cost-path-flow.md)

## Unsplittable commodities

- [One commodity is a single path flow](eq-zero-or-eq-path-flow-of-flow.md)
- [The commodities of a feasible solution are unsplittable](eq-zero-or-eq-path-flow.md)

## Costs and frequencies

- [An arc carries at most the outflow of its tail](le-outflow.md)
- [An arc carries at most the inflow of its head](le-inflow.md)
- [Nonnegative flows have nonnegative outflow](outflow-nonneg.md)
- [An optimum costs at most any weighted path cover](cover-cost-le.md)
- [Estimated frequencies add up to one](sum-variant-frequency.md)
- [Estimated frequencies are nonnegative](variant-frequency-nonneg.md)
- [Estimated frequencies are at most one](variant-frequency-le-one.md)
- [Frequencies of path flows](variant-frequency-path-flow.md)
- [Unsplittable commodities on the forked read graph](forked-eq-zero-or-eq-path-flow.md)
- [Feasible solutions cover the reads](read-frequency-le.md)
