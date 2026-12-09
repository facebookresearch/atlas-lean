# Graphical game

A *graphical game* on players $I$ with strategy sets $S_i$ is given by an undirected graph $G$ on $I$ and, for each player $i$, a local payoff table $u_i : \prod_{j \in N[i]} S_j \to \mathbb{R}$ on the closed neighbourhood $N[i] = \{i\} \cup N(i)$. Player $i$'s payoff at a global profile $s$ is $u_i(s|_{N[i]})$. Every normal-form game is a graphical game on the complete graph.

## Depends on

- [Strategic Game](../../../not-yet-classified/part-02/strategic-game/strategic-game.md)

## Sources

- Michael Kearns, “Graphical Games”, Chapter 7 of N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007 ([author's copy](https://www.cis.upenn.edu/~mkearns/papers/agt-kearns.pdf)), §7.2, Definition 7.1 and the Remarks after it, pp. 161–162 (neighbourhoods $N(i)$ contain $i$ by convention; any normal-form game is a graphical game on the complete graph). Kearns works with $n$ players, finite (binary, the multiaction case being “straightforward”) action sets and payoffs in $[0,1]$; the arbitrary player and strategy sets here follow the Strategic Game convention of this atlas.
