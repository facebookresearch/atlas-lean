# Known state-action MDP

Let $M$ be a finite Markov decision process with nonempty state and action sets $X$ and $B$, transition laws $T(\cdot\mid s,a)$, rewards in $[0,1]$ and discount $0\le\gamma<1$. Fix a table $Q:X\times B\to\mathbb R$ of action estimates and a set $K\subseteq X\times B$ of known pairs, possibly empty or all of $X\times B$.

The **known state-action MDP** $M_K$ keeps the actions and discount of $M$. Its states are those of $X$ together with a distinct new state $z_{s,a}$ for each pair $(s,a)$ outside $K$. Its transitions and rewards are as follows:

- On $K$ use the original reward and transition laws, with no mass assigned to new states.
- At an original state $s$, an action $a$ with $(s,a)\notin K$ pays $(1-\gamma)Q(s,a)$ and leads to $z_{s,a}$ with probability one.
- At $z_{s,a}$ every action pays $(1-\gamma)Q(s,a)$ and returns to $z_{s,a}$ with probability one.

## Depends on

- [Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)

## Proof depends on

None.

## Sources

- A. L. Strehl, L. Li and M. L. Littman, [Reinforcement Learning in Finite MDPs: PAC Analysis](https://www.jmlr.org/papers/volume10/strehl09a/strehl09a.pdf), *Journal of Machine Learning Research* 10 (2009), 2413–2444, §1.2 (pp. 2416–2417) and §3.1, Definition 6 (pp. 2425–2426).
