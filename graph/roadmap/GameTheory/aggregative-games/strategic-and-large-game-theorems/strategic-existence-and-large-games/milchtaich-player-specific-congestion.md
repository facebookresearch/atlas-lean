# Milchtaich's equilibria in player-specific congestion games

Milchtaich proves that singleton congestion games with player-specific nonincreasing payoffs always have pure Nash equilibria reachable by best-reply improvement paths, although these games need not admit a potential.

**Setting.** A singleton congestion game with player-specific payoffs has players $N=\{1,\dots,n\}$, resources $R=\{1,\dots,r\}$ with $r\ge1$, and for each $i\in N$ and $j\in R$ a nonincreasing payoff function $S_{ij}:\{1,\dots,n\}\to\mathbb{R}$. A profile is $\sigma\in R^n$; the load of resource $j$ is $n_j(\sigma)=|\{k\in N:\sigma_k=j\}|$, and player $i$ receives $S_{i\sigma_i}(n_{\sigma_i}(\sigma))$. A best-reply improvement step moves one player to a best reply that strictly raises its payoff.

**Theorem (Milchtaich 1996).** Every such game has a pure-strategy Nash equilibrium, that is, a profile $\sigma$ with

$$
S_{i\sigma_i}\bigl(n_{\sigma_i}(\sigma)\bigr)\ge S_{ij}\bigl(n_j(\sigma)+1\bigr)\quad\text{for all }i\in N\text{ and }j\ne\sigma_i.
$$

Moreover, from every profile there is a finite sequence of best-reply improvement steps ending at a pure Nash equilibrium. The finite improvement property can fail: some such games admit cyclic best-reply improvement paths, so they have no generalized ordinal potential.

## Expansion

- Induct on the number of players: extend an equilibrium of the game with players $1,\dots,n-1$ by placing player $n$ at a best reply.
- Monotonicity localizes newly profitable deviations to players using the resource whose load increased. Use Milchtaich's choice of best-reply moves, rather than an arbitrary best-reply schedule, to construct a finite improvement path to equilibrium. Separate examples show that other schedules can cycle.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Milchtaich, I. (1996). Congestion games with player-specific payoff functions. Games and Economic Behavior 13, 111-124](https://doi.org/10.1006/game.1996.0027)
