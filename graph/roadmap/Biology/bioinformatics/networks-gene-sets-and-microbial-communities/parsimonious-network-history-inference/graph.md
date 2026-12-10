# Graph constructed by a network history

**Graph constructed by a network history** (Patro et al., *Algorithms Mol. Biol.* 7 (2012), 25,
Methods). Its vertices are the Present leaves, and two distinct Present leaves `u` and `v` interact
exactly when an odd number of flip edges join a node of the path `P_u` from `u` to its root to a
node of the path `P_v` from `v` to its root. A history constructs a graph `G` on its Present leaves
when `G` is this graph.
