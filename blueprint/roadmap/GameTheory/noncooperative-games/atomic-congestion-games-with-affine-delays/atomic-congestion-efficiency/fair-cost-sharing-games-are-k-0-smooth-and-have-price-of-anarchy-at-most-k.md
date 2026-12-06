# Fair cost-sharing games are (k, 0)-smooth and have price of anarchy at most k

In the *global connection game* there are $k$ players and a directed graph whose edges $e$ have nonnegative costs $c_e$. Player $i$ chooses a path $P_i$ from its source $s_i$ to its sink $t_i$; the cost of each edge of the constructed network $\bigcup_i P_i$ is split equally among the players whose paths contain it, and the social cost of an outcome is the cost of the constructed network. In every such game the price of anarchy is at most $k$: every pure Nash equilibrium has social cost at most $k$ times the minimum social cost.

## Remarks

**The source's version.** Tardos and Wexler define the game: "We are given a directed graph $G = (V,E)$ with nonnegative edge costs $c_e$ for all edges $e \in E$. There are $k$ players, and each player $i$ has a specified source node $s_i$ and sink node $t_i$ (the same node may be a source or a sink for multiple players). … A strategy for player $i$ is a path $P_i$ from $s_i$ to $t_i$ in $G$." (Section 19.3.1, p. 492), with the mechanism "that splits the cost of an edge evenly among all players whose path contains it" and "The social objective for this game is simply the cost of the constructed network." (p. 493). Of its price of anarchy they write: "It is not hard to show that the price of anarchy can never exceed $k$ on any network (see Exercise 9), and thus this simple example captures the worst-case price of anarchy." (p. 494); their Exercise 19.9 reads "Prove that in the global connection game, the price of anarchy can never exceed $k$, the number of players." (p. 512).

The example is Roughgarden and Tardos's Example 17.2: "Consider the network shown in Figure 17.2. There are $k$ players, each with the same source $s$ and destination $t$. The edge costs are $k$ and $1 + \varepsilon$, where $\varepsilon > 0$ is arbitrarily small. In the optimal outcome, all players choose the lower edge. This outcome is also a Nash equilibrium. On the other hand, suppose that all of the players choose the upper edge. Each player then incurs cost $1$, and if a player deviates to the lower edge, it pays the larger cost of $1 + \varepsilon$. This outcome is thus a second Nash equilibrium, and it has cost $k$." and "The price of anarchy of the game in Example 17.2 is roughly the number of players" (Section 17.2.2, p. 447).

## Depends on

- [Fair cost-sharing game](../../potential-games/fair-cost-sharing.md)

## Proof depends on

None.

## Sources

- É. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press (2007), 487–516, <https://doi.org/10.1017/CBO9780511800481.021>: Section 19.3.1 (pp. 492–494) and Exercise 19.9 (p. 512), read in Tardos's posted copy, which carries the book's pagination.
- T. Roughgarden and É. Tardos, "Introduction to the Inefficiency of Equilibria", in the same volume, 443–460, <https://doi.org/10.1017/CBO9780511800481.019>: Section 17.2.2, Example 17.2 (p. 447), read in Tardos's posted copy.
