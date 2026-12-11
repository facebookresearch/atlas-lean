# Death-birth updating of the donation game on a graph

The matrix, on the sets $S$ of
cooperators of a finite graph $G$ on $N$ vertices with adjacency matrix $A$, of the death-birth
process with selection intensity $w$: the pair $(u, v)$ has the weight
$(1/N) \cdot A_{vu} F(u) / \sum_x A_{vx} F(x)$, where $F = 1 + w \pi$ is the fitness and $\pi$ the
payoff (`payoff`), and the offspring of $u$ takes the place of $v$, so that the next state is
$S \cup \{v\}$ if $u \in S$ and $S \setminus \{v\}$ otherwise (`BdDbMoran.replacementMatrix`). The
entry at $(S, T)$ is the sum of the weights of the pairs whose next state is $T$. The formula is
defined for every $w$, with $x / 0$ read as $0$; when every fitness is positive and every vertex
has a neighbour, the weights are the probabilities of the step in which a uniformly random player
$v$ dies and a neighbour $u$, chosen with probability proportional to its fitness, places an
offspring with its strategy at $v$.

## Sources

- introduced here, for the death-birth process of Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of two strategies on regular graphs", Scientific Reports 6 (2016), 39181, Methods, "DB updating", Eq. (21) (the jump probabilities of its rate-$N$ chain), which is stated there for a connected $k$-regular graph.
