# Stationary cooperation probabilities under crosstalk

Consider $N$ players, each pair $i \ne j$ meeting to play one round of a repeated two-action game
with probability $w_{ij} = w_{ji} \ge 0$ per round, where $w_{ii} = 0$ and
$\sum_{i<j} w_{ij} = 1$; write $\bar w_i = \sum_{j=1}^N w_{ij}$ for the probability that the next
round involves player $i$. Each player $i$ uses a reactive strategy $(p_i, q_i) \in [0,1]^2$ and
keeps, for every co-player, an automaton whose state is $C$ or $D$: after a round the state towards
that co-player becomes $C$ with probability $p_i$ if the co-player cooperated and with probability
$q_i$ if it defected. **Crosstalk** of rate $\gamma \in [0,1]$ means that, when a round is played,
each player acts with probability $1 - \gamma$ on the state held towards the current co-player and
with probability $\gamma$ on the state updated in its own previous round, against whoever that
co-player was.

Let $y_{ij}^t$ be the probability that player $i$ is in state $C$ towards player $j$ at time $t$, and $y_i^t$ the probability that $i$ is in state $C$ towards its previous co-player. Then, by the [crosstalk recursion](../crosstalk-step.md),

$$y_{ij}^{t+1} = (1 - w_{ij})\,y_{ij}^t
 + (1-\gamma)\,w_{ij}\bigl(y_{ji}^t p_i + (1 - y_{ji}^t) q_i\bigr)
 + \gamma\,w_{ij}\bigl(y_{j}^t p_i + (1 - y_{j}^t) q_i\bigr).$$

For states $y = (y_{ij})$ write $\bar y_i = \sum_{k=1}^N (w_{ik}/\bar w_i)\, y_{ik}$ for the [average state](../average-state.md) of player $i$, read as $0$ when $\bar w_i = 0$. Call $y$ a **steady state** when it is a fixed point of the recursion with $y_i^t = \bar y_i$ for every $i$.

**Theorem.** Let the weights be real with $w_{ij} = w_{ji} \ge 0$ and $w_{ii} = 0$, and let $\gamma$, $p_i$, $q_i$ be real; nothing else is assumed (neither $\sum_{i<j} w_{ij} = 1$, nor $\bar w_i > 0$, nor $p_i, q_i, \gamma \in [0,1]$). Then:

1. $y$ is a steady state if and only if it [solves the inhomogeneous linear system](../solves-crosstalk-system.md)

    $$y_{ij} - (1-\gamma)(p_i - q_i)\,y_{ji} - \gamma\,(p_i - q_i)\,\bar y_j = q_i
    \qquad (i \ne j,\ w_{ij} > 0),$$

    one equation for each ordered pair that meets with positive probability;
2. if $w_{ij} = 0$, the recursion leaves $y_{ij}$ unchanged, whatever the states and the previous co-player states;
3. two states that agree at every pair with $w_{ij} \ne 0$ are both steady states or neither: every value of an entry $y_{ij}$ with $w_{ij} = 0$ is stationary;
4. two such states both solve the system or neither: such entries never enter it;
5. the system has $N(N-1)$ equations exactly when $w_{ij} > 0$ for all $i \ne j$ (for example the complete graph).

## Remarks

The source's claims beyond the statement above. The source states that "the Eqs. (2) represent a system of $N(N-1)$ linear equations in the unknowns $y_{ij}$ with $i \ne j$" (Methods, "Analytical derivation of steady-state payoffs").

At $\gamma = 0$ the system decouples into independent pairs and reproduces standard direct
reciprocity, where $y_{ij}$ depends only on the pair $(i,j)$. For $\gamma > 0$ every game is
coupled to every other game the two players take part in, so one defection can propagate through
the interaction network; a player using Tit-for-Tat ($p = 1$, $q = 0$) transmits such a cascade
without damping, whereas generous Tit-for-Tat ($p = 1$, $0 < q < 1$) contracts it.

## Sources

- J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee, M. A. Nowak, "Crosstalk in concurrent repeated
  games impedes direct reciprocity and requires stronger levels of forgiveness",
  Nature Communications 9 (2018) 555, Methods, "Analytical derivation of steady-state payoffs", Eqs. (1) and (2),
  <https://doi.org/10.1038/s41467-017-02721-8> (PMC5803203): item 1 is the source's passage from Eq. (1) to Eq. (2), for the pairs with $w_{ij} > 0$; items 2 to 5 are derived here.
