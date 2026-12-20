# Birth-death updating of the donation game on a graph

The matrix, on the sets $S$ of
cooperators of a finite graph $G$ with adjacency matrix $A$, of the birth-death process with
selection intensity $w$: the pair $(u, v)$ has the weight
$F(u) / \sum_x F(x) \cdot A_{uv} / \sum_y A_{uy}$, where $F = 1 + w \pi$ is the fitness and $\pi$
the payoff (`payoff`), and the offspring of $u$ takes the place of $v$, so that the next state is
$S \cup \{v\}$ if $u \in S$ and $S \setminus \{v\}$ otherwise (`BdDbMoran.replacementMatrix`). The
entry at $(S, T)$ is the sum of the weights of the pairs whose next state is $T$. The formula is
defined for every $w$, with $x / 0$ read as $0$; when every fitness is positive and every vertex
has a neighbour, the weights are the probabilities of the step in which a player $u$, chosen with
probability proportional to its fitness, places an offspring with its strategy at a uniformly
random neighbour $v$ of $u$.

## Sources

- introduced here, for the birth-death process of Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of two strategies on regular graphs", Scientific Reports 6 (2016), 39181, Methods, "BD updating", Eq. (55) (the jump probabilities of its chain), which is stated there for a connected $k$-regular graph.
