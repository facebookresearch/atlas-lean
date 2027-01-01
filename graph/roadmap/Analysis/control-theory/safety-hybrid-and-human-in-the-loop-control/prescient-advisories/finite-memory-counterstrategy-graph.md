# Finite-memory counterstrategy graph

Fix the GR(1) advisory game with states $Q$, initial states $I$, input variables $X$ and output variables $Y$. An environment strategy uses finite memory $M$, an initial memory value $m_0$ and a relation

$$
\eta\subseteq Q\times M\times 2^X\times M.
$$

It selects legal next inputs and updates the memory. It is a **counterstrategy** from an initial state if every play from that state following its choices is won by the environment.

For a given counterstrategy the vertices are game states paired with memory values. The initial vertices are $I\times\{m_0\}$. There is an edge from $(q,m)$ to $((x',y'),m')$ exactly when $(q,m,x',m')\in\eta$ and $y'$ is a legal system response to $x'$ at $q$. Thus one edge is one complete round. The projection $\theta(q,m)=q$ forgets the memory.

## Depends on

- [The GR(1) game for advisory synthesis](gr1-games-and-realizability.md)
- [Directed adjacency graph](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/adjacency-list/directed-adjacency.md)

## Sources

- W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, [*Synthesis for Human-in-the-Loop Control Systems*](https://sites.bu.edu/depend/files/2017/02/hilp-tacas14.pdf#page=8), TACAS 2014, §§4.3–4.4, pp. 7–8 (authors' pagination).
