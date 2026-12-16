# Rooted Binary Network

A **topological rooted binary phylogenetic network** on the taxon set `X`
(Allman–Baños–Mitchell–Rhodes 2023, Definition 1; Solís-Lemus–Ané 2016; Baños 2019): a finite
directed acyclic multigraph with vertices `V` and edges `E`, the edge `e` running from its parent
`src e` to its child `tgt e`, such that

* the root has in-degree `0` and out-degree `2`;
* the leaves, the nodes of in-degree `1` and out-degree `0`, are labelled bijectively by `X`;
* every other node is a tree node, of in-degree `1` and out-degree `2`, or a hybrid node, of
  in-degree `2` and out-degree `1`.

Several edges may join the same two nodes. The network is connected
(`RootedBinaryNetwork.connected`), as every node lies below the root.
