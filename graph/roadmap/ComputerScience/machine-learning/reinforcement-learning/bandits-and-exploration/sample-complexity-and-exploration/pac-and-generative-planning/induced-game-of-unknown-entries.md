# Induced game of unknown entries

Let $M$ be a fixed-sum stochastic game with finite nonempty state set $S$, finite nonempty action sets $A$ and $B$, and rewards in $[0,R_{\max}]$, where $R_{\max}>0$. An entry $(s,a,b)$ specifies the state and both players' actions. Let $L\subseteq S\times A\times B$ consist of the entries marked unknown.

**Definition.** The induced game $M_L$ is the [General-sum stochastic game](general-sum-stochastic-game.md) that keeps the action sets and adds one state $G_0\notin S$. Its reward pairs, in the order first player then adversary, and its transitions are as follows:

- At an original entry outside $L$, keep both rewards and the distribution on $S$ from $M$, assigning probability zero to $G_0$.
- At an entry in $L$, pay $(R_{\max},0)$ immediately and move to $G_0$ with probability one.
- At $G_0$, every joint action pays $(R_{\max},0)$ and leaves the state at $G_0$.

For $L=\varnothing$ the first rule applies at every original entry. For $L=S\times A\times B$ the second rule applies at every original entry. In both cases the third rule still applies.

The second rule uses the optimistic reward even when the actual reward has already been observed but the entry is still marked unknown.

The two rewards of $M_L$ need not have a constant sum at a state, so $M_L$ is in general not a fixed-sum game, even though $M$ is.

## Depends on

- [Fixed-sum stochastic game](fixed-sum-stochastic-game.md)
- [Fixed-sum two-player stochastic game](../fixed-sum-stochastic-game.md)
- [General-sum stochastic game](general-sum-stochastic-game.md)

## Proof depends on

None.

## Sources

- R. I. Brafman and M. Tennenholtz, [*R-max – A General Polynomial Time Algorithm for Near-Optimal Reinforcement Learning*](https://www.jmlr.org/papers/volume3/brafman02a/brafman02a.pdf), *Journal of Machine Learning Research* 3 (2002), §2.1, pp. 216–217 (Definition 1 and payoff bounds), §3, pp. 218–219 (entries and updates), and §4, p. 222 (Definition 5 and footnote 5).
