# Fourfold observation-window bound for finite Markov chain occupancy

Let $(X_h)_{h\ge 0}$ be a time-homogeneous Markov chain on a nonempty finite set $\mathcal X$ with $n=|\mathcal X|$, with any initial distribution and any stochastic transition matrix on $\mathcal X$. For $x\in\mathcal X$ and integer $h\ge 0$, write $p_h(x)=\Pr(X_h=x)$, the probability of occupying $x$ at time $h$, not necessarily for the first time. Then for each $x\in\mathcal X$,

$$
\sum_{h=0}^{4n-1}p_h(x)\le 4n^{4n}\sum_{h=0}^{n-1}p_h(x).
$$

## Depends on

None.

## Proof depends on

- [Shortening a finite Markov chain prefix without lowering its probability](markov-prefix-loop-deletion.md)

## Sources

- Y. Li, R. Wang, and L. F. Yang, "Settling the Horizon-Dependence of Sample Complexity in Reinforcement Learning", FOCS 2021, doi:10.1109/FOCS52979.2021.00097; arXiv:2111.00633v1, Lemma 4.2, p. 12.
