# Join membership by the last edges

A vertex $z$ is in $J(S)$ exactly when there are
vertex-disjoint finite walks from two vertices $x,y \in S$ to predecessors $a,b$ of $z$.
The two walks include their starting and ending vertices in the disjointness check, and may
have zero edges: the edges $a \to z$ and $b \to z$ still have to be appended. Disjointness
forces $x \ne y$ (and $a \ne b$), but does not forbid one of the walks from visiting $z$.
