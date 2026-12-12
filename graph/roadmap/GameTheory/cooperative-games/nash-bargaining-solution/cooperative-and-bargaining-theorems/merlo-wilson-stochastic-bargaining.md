# Merlo-Wilson stochastic bargaining

Merlo and Wilson analyzed unanimity bargaining over a surplus that evolves randomly, showing that stationary equilibrium payoffs are unique and that agreement is reached exactly when an optimal-stopping rule for the total surplus says to stop, so any delay is efficient.

**Setting.** There are $n\ge 2$ players and a Markov chain $(s_t)$ on a finite state space with transition matrix $Q$. In state $s$ the cake has size $c(s)\ge 0$ and a proposer $\rho(s)\in\{1,\dots,n\}$ is designated. The proposer offers a division $x\in\mathbb{R}^n_{\ge 0}$ with $\sum_ix_i\le c(s)$; if all other players accept, the game ends with payoffs $\delta^tx$, otherwise the state moves according to $Q$. All players share the discount factor $\delta\in(0,1)$. A stationary subgame perfect equilibrium uses strategies depending only on the current state and offer.

**Theorem (Merlo and Wilson 1995).** There is a unique stationary subgame perfect equilibrium payoff function $w=(w_1,\dots,w_n)$ of the state. Its total $W(s)=\sum_iw_i(s)$ is the value of the optimal stopping problem

$$
W(s)=\max\Bigl\{c(s),\ \delta\sum_{s'}Q(s,s')W(s')\Bigr\},
$$

With sequential responses to the proposal, agreement occurs when $c(s)>\delta\sum_{s'}Q(s,s')W(s')$ and does not occur when the inequality is reversed. At equality either decision is optimal and both give the same continuation payoff vector; immediate agreement there may be selected by a tie convention. In an agreement the proposer pays every responder their discounted continuation value and keeps the remainder. Hence the agreement time maximizes the expected discounted surplus, and equilibrium delay is efficient.

## Depends on

None.

## Proof depends on

None.

## Expansion

- In a stationary equilibrium a responder accepts iff offered at least her discounted continuation value, so the proposer agrees exactly when the cake covers the sum of continuation values.
- Summing payoffs shows that $W$ solves the stopping Bellman equation, a contraction with modulus $\delta$, hence $W$ is unique.
- Individual payoffs then satisfy a linear system with a contraction structure, giving uniqueness of $w$.

## Sources

- Merlo, A., and Wilson, C. (1995). A stochastic model of sequential bargaining with complete information. Econometrica 63, 371-399. [doi:10.2307/2951630](https://doi.org/10.2307/2951630)
