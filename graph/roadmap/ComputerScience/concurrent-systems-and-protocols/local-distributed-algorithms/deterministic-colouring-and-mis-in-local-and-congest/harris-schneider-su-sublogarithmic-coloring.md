# Randomized $(\Delta+1)$-colouring in $O(\sqrt{\log \Delta}) + 2^{O(\sqrt{\log\log n})}$ rounds

In the LOCAL model a randomized algorithm computes, with high probability, a proper colouring of an n-vertex graph of maximum degree Δ from lists of Δ + 1 colours, in particular a (Δ+1)-colouring, in O(√log Δ) + 2^{O(√log log n)} rounds, the first o(log n)-round bound valid for every graph.

**Theorem (Harris, Schneider and Su, 2018).** Let $G = (V, E)$ be a graph with $n$ vertices and maximum degree $\Delta$, run as a network in the LOCAL model (synchronous rounds; in each round every vertex sends a message of arbitrary size to each neighbour, receives its neighbours' messages and performs unbounded local computation; the complexity is the number of rounds until every vertex has committed to its output). Every vertex has a distinct identifier from $\{1, \dots, n^{c}\}$ for a constant $c$, all vertices know $n$ and $\Delta$, and every vertex $v$ is given as input an explicit list (palette) $\mathrm{Pal}(v)$ of $\Delta + 1$ colours, each encoded in $O(\log n)$ bits; the case $\mathrm{Pal}(v) = \{1, \dots, \Delta + 1\}$ for all $v$ is $(\Delta+1)$-colouring. Write $\log x$ for $\log_2 \max\{x, 2\}$, so that all logarithms below are defined and positive. Fix any constant $K' > 0$. There is a randomized LOCAL algorithm that, with probability at least $1 - n^{-K'}$, assigns to every vertex $v$ a colour $\chi(v) \in \mathrm{Pal}(v)$ with $\chi(u) \ne \chi(v)$ for every edge $uv \in E$, within

$$
O\bigl(\sqrt{\log\Delta}\bigr) + 2^{O(\sqrt{\log\log n})} \text{ rounds}.
$$

When $\Delta = 0$ every vertex chooses any colour of its palette in $0$ rounds; the bound is meant for all $n \ge 1$ with the clipped logarithms, and the hidden constants depend on $K'$ and $c$.

## Expansion

The algorithm decomposes $G$ deterministically, in a constant number of rounds, into sparse vertices and dense components (almost-cliques): for a density parameter $\varepsilon < 1/5$ chosen as $2^{-\Theta(\sqrt{\log \Delta})}$, each almost-clique $C$ has weak diameter at most $2$, size at most $(1 + 3\varepsilon)\Delta$, and every vertex of $C$ has at most $3\varepsilon\Delta$ neighbours outside $C$, so a leader can read the palettes of $C$ and colour it centrally. An initial step, in which every vertex tries a random colour of its palette with small probability, creates by the source's surplus lemma a colour surplus (palette size minus uncoloured degree) of order at least $\varepsilon^2\Delta$ at every sparse vertex with high probability. Then $\lceil\sqrt{\ln\Delta}\,\rceil$ dense colouring steps are run. In each, the leader of an almost-clique $C$ draws a uniformly random ordering of the uncoloured vertices of $C$ and processes them in that order: each vertex receives a colour chosen uniformly at random from the colours of its own palette not yet used by earlier vertices of $C$ and not used by its already coloured neighbours, if such a colour exists, and is otherwise left uncoloured. This respects the arbitrary differing lists, because each vertex draws only from its own remaining palette, and the density bound keeps enough free colours for most vertices; afterwards a vertex keeps its colour unless an external neighbour took the same colour in the same step, which the small external degree makes unlikely, and every remaining dense vertex has $O(\log n) \cdot 2^{O(\sqrt{\log \Delta})}$ uncoloured neighbours with high probability. The sparse vertices are then coloured by a list-colouring algorithm for vertices with large surplus, and the residual low-degree graph by a graph-shattering colouring algorithm, each in $O(\sqrt{\log\Delta}) + 2^{O(\sqrt{\log\log n})}$ rounds; the term $2^{O(\sqrt{\log\log n})}$ comes from the deterministic network decomposition used on the small components left by shattering.

Key unstated prerequisites needed before this node is ready for formalization:

- The LOCAL model with identifiers from a polynomial range and explicit list inputs of $\Delta + 1$ colours.
- The sparse/dense (almost-clique) decomposition and its density parameters.
- The surplus lemma for the initial random trial and the constrained random ordering used in dense steps.
- Graph shattering and deterministic network decomposition for the residual components.

## Depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)

## Proof depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Graph shattering after a randomized pre-shattering phase](graph-shattering-lemma.md)
- [Subpolynomial deterministic network decomposition before polylogarithmic time](../deterministic-network-decomposition/panconesi-srinivasan-network-decomposition.md)

## Sources

- David G. Harris, Johannes Schneider and Hsin-Hao Su, "Distributed $(\Delta+1)$-Coloring in Sublogarithmic Rounds", *Journal of the ACM* 65(4), 2018, 1–21, [https://doi.org/10.1145/3178120](https://doi.org/10.1145/3178120) (main result, stated in the abstract).
- David G. Harris, Johannes Schneider and Hsin-Hao Su, "Distributed $(\Delta+1)$-Coloring in Sublogarithmic Rounds", arXiv version, [https://arxiv.org/abs/1603.01486v4](https://arxiv.org/abs/1603.01486v4) (abstract; Section 1.2 for the result and the meaning of high probability; Section 4, Algorithm 1, for the overall algorithm; Corollaries 3.5 and 3.10, Theorem 5.6 and Theorem 7.6 for the decomposition and the analysis).
