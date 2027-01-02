# R-max for discounted MDPs

Consider an infinite run in a finite Markov decision process $M$ with nonempty state and action sets $X$ and $B$ and discount $0\le\gamma<1$. For each pair $(s,a)$ there is a reward distribution on $[0,1]$ and a next-state distribution on $X$. Write $Q^*(s,a)$ for the optimal expected discounted return starting with action $a$ at state $s$. The inputs are $X,B,\gamma$, a positive integer $m$, a tolerance $b>0$ and an admissible table $U$ satisfying

$$Q^*(s,a)\le U(s,a)\le V_{\max}\le 1/(1-\gamma)$$

for every $(s,a)$, with $V_{\max}$ an upper bound on the table.

**Discounted R-max** starts in an arbitrary state with estimates $Q=U$, visit counts $n(s,a)=0$, reward sums $w(s,a)=0$ and successor counts $c(s,a,y)=0$ for all $s,y\in X$ and $a\in B$. Repeat the following steps:

1. In the current state $s$, choose a maximizer $a$ of $Q(s,\cdot)$ and observe the reward $r$ and next state $y$.
2. If $n(s,a)<m$, increment $n(s,a)$ and $c(s,a,y)$ by one and add $r$ to $w(s,a)$. Otherwise leave all tables unchanged.
3. Only if this increment brings $n(s,a)$ to $m$, sweep the known pairs once for each integer $i$ in the range

    $$1\le i\le\left\lceil\frac{\ln(1/(b(1-\gamma)))}{1-\gamma}\right\rceil.$$

    Each sweep visits every $(x,u)$ with $n(x,u)=m$ once, assigning in place

    $$Q(x,u)\gets\frac{w(x,u)}m+\gamma\sum_{z\in X}\frac{c(x,u,z)}m\max_{v\in B}Q(z,v).$$

    All other entries retain their initial values $U(x,u)$.
4. Continue from $y$.

Here $b$ denotes the input written $\varepsilon_1$ in line 18 of Algorithm 1.

## Depends on

- [Sample complexity of exploration](../sample-complexity-of-exploration.md)
- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Optimal value of a discounted Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/optimal-value.md)
- [Q-value of an action](../../../../../../heuristic-search-and-planning/value-iteration/q-value.md)
- [Q-function Bellman optimality operator](../../../../stochastic-approximation-and-q-learning/temporal-difference-learning/return-based-off-policy-learning/q-function-bellman-optimality-operator.md)

## Proof depends on

None.

## Sources

- A. L. Strehl, L. Li and M. L. Littman, [Reinforcement Learning in Finite MDPs: PAC Analysis](https://www.jmlr.org/papers/volume10/strehl09a/strehl09a.pdf), *Journal of Machine Learning Research* 10 (2009), 2413–2444, §§1.2–1.4 (pp. 2416–2417), §2.1, equation (4) and Algorithm 1 (pp. 2419–2422), and §3.1, Definition 5 (p. 2425).
