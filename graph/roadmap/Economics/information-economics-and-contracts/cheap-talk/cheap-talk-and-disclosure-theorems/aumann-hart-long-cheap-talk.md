# Aumann–Hart long cheap talk

In two-player games with one-sided incomplete information, the outcomes achievable by unbounded cheap talk before play are exactly the starting points of dimartingales converging to equilibrium points of the one-shot game.

**Setting.** Player 1 knows $k$ in a finite set $K$ drawn from $p^0\in\Delta(K)$. The players talk for as many rounds as they wish, sending messages simultaneously each round, and then play once the finite game with payoffs $A^k(i,j)$ to player 1 and $B^k(i,j)$ to player 2. An outcome is $(a,\beta)$ with $a\in\mathbb R^K$ listing type payoffs and $\beta$ player 2's payoff.

**Definition (terminal set and dimartingale).** Let $\mathcal F$ be the set of $(a,\beta,p)$ for which there are mixed actions $x^k$ and $y$ with: each $x^k$ a best reply of type $k$ to $y$, $y$ a best reply to $\sum_k p^kx^k$, $a^k=A^k(x^k,y)$ when $p^k>0$, $a^k\ge\max_iA^k(i,y)$ for all $k$, and $\beta=\sum_kp^kB^k(x^k,y)$. A bounded martingale $(a_t,\beta_t,p_t)_{t\ge1}$ is a dimartingale if, for every $t$, almost surely

$$
a_{t+1}=a_t\quad\text{or}\quad p_{t+1}=p_t .
$$

**Theorem (Aumann and Hart 2003).** $(a,\beta)$ is an equilibrium outcome of long cheap talk at $p^0$ if and only if some dimartingale with $(a_1,\beta_1,p_1)=(a,\beta,p^0)$ converges almost surely to a limit in $\mathcal F$.

The resulting set contains the diconvex hull of $\mathcal F$ at $p^0$ and can be strictly larger than the outcome set of any bounded number of rounds.

## Expansion

- Necessity: along any equilibrium, conditional expected type payoffs and beliefs form a martingale; rounds where player 1's messages move beliefs keep type payoffs fixed by indifference, and jointly controlled lotteries keep beliefs fixed.
- Sufficiency: implement belief moves by type-dependent messages and payoff moves by jointly controlled lotteries, then play the terminal equilibrium.
- Use the individual-rationality bounds in $\mathcal F$ to deter deviations through punishment.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Sources

- [Aumann, R. and Hart, S. (2003). Long Cheap Talk. Econometrica 71, 1619–1660](https://doi.org/10.1111/1468-0262.00465)
