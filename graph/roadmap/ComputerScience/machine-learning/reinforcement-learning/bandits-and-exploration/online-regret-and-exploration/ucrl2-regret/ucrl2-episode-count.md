# Number of episodes started by UCRL2

Consider any run of UCRL2 on an MDP with $S\ge 1$ states and $A\ge 1$ actions, with confidence parameter $\delta\in(0,1)$, from any initial state. For an integer $T\ge SA$, let $m$ count the episodes whose start times $t_k$ satisfy $t_k\le T$, including the episode containing step $T$ even if it is unfinished.

Here $t_1=1$. For a pair $(s,a)$, write $N_k(s,a)$ for the number of visits before $t_k$ and $v_k(s,a)$ for the number so far in episode $k$. Before playing the action $a$ prescribed by the episode's policy at the current state $s$, UCRL2 starts a new episode instead if $v_k(s,a)$ has reached $\max\{1,N_k(s,a)\}$. In particular the threshold for a previously unvisited pair is one.

Then

$$
m\le SA\log_2\!\left(\frac{8T}{SA}\right).
$$

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [UCRL2 and extended value iteration](../ucrl2-and-extended-value-iteration.md)

## Proof depends on

- [Finite Jensen inequality for concave functions](../../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- T. Jaksch, R. Ortner and P. Auer, [Near-optimal Regret Bounds for Reinforcement Learning](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf), *Journal of Machine Learning Research* 11 (2010), 1563–1600: Figure 1, steps 1, 2 and 6 (p. 1570), Section 4.1 (p. 1574, definition of $m$), Appendix C.2, Proposition 18 and its proof (p. 1593, (45) and the comparison of the arithmetic and geometric means that follows it).
