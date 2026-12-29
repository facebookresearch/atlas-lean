# Values in an empirical known state-action MDP

Let $M$ be a finite [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with states $\mathcal S$, actions $\mathcal A$, reward distributions on $[0,1]$ with means $r(s,a)$, transition laws $p(\cdot\mid s,a)$ and discount $0\le\gamma<1$. Let $U\colon\mathcal S\times\mathcal A\to[0,1/(1-\gamma)]$. For a set $K$ of state-action pairs, the *known state-action MDP* $M_K$ has the states of $M$ and one more state $z_{s,a}$ for each pair $(s,a)\notin K$. It has the rewards and transitions of $M$ on the pairs in $K$; a pair $(s,a)\notin K$ pays $(1-\gamma)U(s,a)$ and moves to $z_{s,a}$, which every action keeps in place with the same reward.

Run a learning algorithm in $M$, which chooses each action from the history. Let $m\ge1$. For a pair that is visited at least $m$ times during the run, let $\hat r(s,a)$ be the mean reward and $\hat p(\cdot\mid s,a)$ the vector of the frequencies of the next states at its first $m$ visits. For a set $K$ of such pairs let $\hat M_K$ be the MDP $M_K$ with $\hat r$ and $\hat p$ in place of $r$ and $p$ on the pairs in $K$.

Let $S$ and $A$ be the numbers of states and actions, let $\varepsilon>0$ and $0<\delta<1$, and suppose that

$$
m\ge\frac{8}{\varepsilon^2(1-\gamma)^4}\Bigl((S+1)\ln2+\ln\frac{SA}{\delta}\Bigr).
$$

Then, with probability at least $1-\delta$, for every set $K$ of pairs that are visited at least $m$ times, for every deterministic stationary policy $\pi$ and every state $s$,

$$
\bigl|V^\pi_{\hat M_K}(s)-V^\pi_{M_K}(s)\bigr|\le\varepsilon .
$$

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Value of a policy](../../../../../heuristic-search-and-planning/value-iteration/policy-value.md)

## Proof depends on

- [L¹ deviation inequality for the empirical distribution](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-le-empirical-l1-dist-le.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [A policy's value satisfies its Bellman equation](../../../../../heuristic-search-and-planning/value-iteration/policy-bellman-policy-value.md)

## Expansion

A good expansion gives separate pages for the bound on the values of two models with close rewards and transition laws, and for the independence of the outcomes at the first $m$ visits of a pair, completed by independent draws if there are fewer visits.

## Sources

- ATLAS, [PAC-MDP theorem for optimistic greedy algorithms](pac-mdp-theorem-for-optimistic-algorithms.md), for the known state-action MDP only. The statement in this form is derived here.
- A. L. Strehl, L. Li and M. L. Littman, "Reinforcement Learning in Finite MDPs: PAC Analysis", *Journal of Machine Learning Research* 10 (2009), 2413–2444, Section 3.2, Event A1 and Lemma 15, for the high-probability statement with an unspecified constant, and Lemma 12, attributed there to Strehl and Littman (2005), for the bound on the values of two models with close rewards and transition laws (not read; unverified). The explicit constant, the argument that the outcomes at the first $m$ visits of a pair are independent, and the form with the known state-action MDP are derived here.
