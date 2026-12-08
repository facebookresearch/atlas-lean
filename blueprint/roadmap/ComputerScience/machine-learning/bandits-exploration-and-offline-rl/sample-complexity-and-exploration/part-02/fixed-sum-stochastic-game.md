# Fixed-sum two-player stochastic game

A fixed-sum two-player stochastic game on a finite
set $S$ of states, in which the agent chooses its actions in a set $A$ and the adversary in a set
$B$, consists of

* for every state $s$ and joint action $(a, b) \in A \times B$, the agent's payoff
  $r(s, (a, b))$ (`reward`) and the adversary's payoff $r'(s, (a, b))$ (`adversaryReward`): the
  reward matrix of the stage game in the state $s$, in strategic form;
* for all states $s, s'$ and every joint action $(a, b)$, the probability $P(s, (a, b), s')$
  (`prob`) of moving from $s$ to $s'$ when the agent plays $a$ and the adversary plays $b$, with
  $P(s, (a, b), s') \ge 0$ and $\sum_{s'} P(s, (a, b), s') = 1$ (`stochastic`);
* a bound $R_{\max}$ (`rmax`),

such that each stage game is fixed-sum, that is, for every state $s$ there is a constant $c_s$
with $r(s, (a, b)) + r'(s, (a, b)) = c_s$ for every joint action $(a, b)$ (`fixedSum`), and both
players' payoffs lie in $[0, R_{\max}]$ (`reward_mem`, `adversaryReward_mem`). The agent's
payoffs and the transition probabilities form the Markov decision process `toMDP` on the joint
actions.

## Sources

- Brafman and Tennenholtz (2002), Definition 1 (Section 2.1, p. 216), with states $\{1, \dots, N\}$, one action set $\{a_1, \dots, a_k\}$ for both players (here $B = A$) and $P_M(s, s', a, b)$ for $P(s, (a, b), s')$, and the payoffs normalized to $[0, R_{\max}]$ (p. 217).
