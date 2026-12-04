# Back-door criterion

The back-door criterion for the effect of node $k$ on node $y$ with adjustment set $Z$, in the graph of a Bayesian network $b$: no node of $Z$ is a descendant of $k$ (every node counts as its own descendant, so $k \notin Z$), and $Z$ blocks every path from $k$ to $y$ that begins with an edge into $k$.
