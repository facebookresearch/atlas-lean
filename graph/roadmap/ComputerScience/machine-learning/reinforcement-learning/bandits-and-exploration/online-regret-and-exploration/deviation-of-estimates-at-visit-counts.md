# Deviation of the empirical estimates of an MDP at random visit counts

Let $M$ be a finite [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) in which taking action $a$ in state $s$ yields a pair $(r,s')$ of a reward in $[0,1]$ and a next state, with joint law $\nu_{s,a}$. A learning algorithm started in a state $s_1$ chooses each action $a_t$ from the history $s_1,a_1,r_1,\dots,r_{t-1},s_t$, possibly with the help of a random variable $U$ that is drawn beforehand. Given $U$, the history and the current pair $(s,a)$, the outcome has the law $\nu_{s,a}$. Let $\bar r(s,a)$ be the mean reward and $p(\cdot\mid s,a)$ the law of the next state under $\nu_{s,a}$, and let $S$ be the number of states.

Fix a pair $(s,a)$ and $t\ge1$. Let $N$ be the number of visits to $(s,a)$ before step $t$, and, if $N\ge1$, let $\hat r$ be the mean of the rewards and $\hat p$ the vector of the frequencies of the next states observed at these visits. Then for all $\varepsilon_1,\dots,\varepsilon_{t-1}\ge0$

$$
\Pr\bigl[N\ge1,\ \lVert\hat p-p(\cdot\mid s,a)\rVert_1\ge\varepsilon_N\bigr]\le2^S\sum_{n=1}^{t-1}e^{-n\varepsilon_n^2/2},
$$

$$
\Pr\bigl[N\ge1,\ |\hat r-\bar r(s,a)|\ge\varepsilon_N\bigr]\le2\sum_{n=1}^{t-1}e^{-2n\varepsilon_n^2}.
$$

The bounds hold for every learning algorithm, although $N$ depends on the observed rewards and states.

## Depends on

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)

## Proof depends on

- [Outcomes at successive visits of a state-action pair come from an independent table](visit-outcomes-from-an-independent-table.md)
- [L¹ deviation inequality for the empirical distribution](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-le-empirical-l1-dist-le.md)
- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Expansion

A good expansion replaces the run by the run on the table and takes a union bound over the possible values $n$ of $N$.

## Sources

- ATLAS, [L¹ distance from the empirical frequencies of a sample to a vector](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/empirical-l1-dist.md), for the distance only. The statement is derived here.
