# Normalized countably branching diamond

Start at level $0$ with a single edge joining two distinct vertices. To pass from level $n$ to level $n+1$, keep the old vertices and remove all old edges. For each old edge $e=(a,b)$ and each $i\in\mathbb N$, add a new vertex $m_{e,i}$ and the edges $(a,m_{e,i})$ and $(m_{e,i},b)$. All these new vertices are distinct, including across different parent edges. The ordering of the two endpoints records the order of subdivision, not a restriction on travel.

Write $V_n$ and $E_n$ for the vertices and edges at level $n\ge0$. The normalized distance $d_n(u,v)$ for $u,v\in V_n$ is $2^{-n}$ times the minimum number of edges in an undirected walk from $u$ to $v$, with distance zero if no walk exists.

## Sources

- OpenAI, *DiamondDistortion*, revision `fd4aeeb2`: [`Edge, Vertex, endpoint, graph`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L15-L34), [`distance`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Analysis/DiamondDistortion/DiamondGraph.lean#L205-L207).
- The [DiamondDistortion check](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L4236-L4272) for [this release](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L2-L7) covers the proof of [`OAI.DiamondDistortion.headline_all_pairs`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/DiamondDistortion.json#L1-L12), not separate comparisons for its supporting lemmas.
