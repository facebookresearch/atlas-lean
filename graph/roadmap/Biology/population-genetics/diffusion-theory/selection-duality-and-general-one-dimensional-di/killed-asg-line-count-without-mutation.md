# Line counts of the killed and ordinary ancestral selection graphs without mutation

Fix a selection coefficient $\sigma\ge 0$, an initial count $n\in\mathbb N_0$ and type probabilities $\nu_0,\nu_1\in[0,1]$ with $\nu_0+\nu_1=1$. Let $R$ be the [line count](line-count.md) of the [killed ancestral selection graph](killed-ancestral-selection-graph.md) in the diffusion limit, with selection coefficient $\sigma$, mutation rate $\vartheta=0$ and probabilities $\nu_0,\nu_1$. Let $N$ be the [ordinary non-explosive line count](realized-asg-line-counting-process-countable-ctm.md) with branching rate $\sigma$ per line and coalescence rate one per unordered pair. Start both counts at $n$.

Write $\iota$ for the inclusion of $\mathbb N_0$ into the [state space](state.md) $\mathbb N_0\cup\{\Delta\}$ of $R$, where $\Delta$ is the cemetery state. At each backward time $t\ge 0$ the two counts have the same distribution on this space:

$$\mathcal L(R_t)=\mathcal L(\iota(N_t)).$$

Here $0$ is an absorbing count in both chains, distinct from $\Delta$.

## Depends on

- [State space of the killed line count](state.md)
- [Line count at a given backward time](line-count.md)
- [Killed ancestral selection graph](killed-ancestral-selection-graph.md)
- [The ancestral selection graph line count as a non-explosive chain](realized-asg-line-counting-process-countable-ctm.md)

## Proof depends on

- [Jump rates of the killed line count](jump-rate.md)
- [Holding time and next state of the killed line count](step-law.md)
- [Killed ancestral selection graph](killed-ancestral-selection-graph.md)
- [Uniqueness of the non-explosive line-count law](realized-asg-line-counting-process-countable-ctm.md)

## Sources

- E. Baake and A. Wakolbinger, [*Lines of descent under selection*](https://arxiv.org/abs/1710.08209v1), Journal of Statistical Physics 172 (2018). In arXiv:1710.08209v1, §3, p. 8 gives the ordinary graph rates; §4, p. 10, (6) gives the killed chain and its absorbing states, and the explanation following Proposition 1, (7), identifies its count at $\vartheta=0$ with the number of potential ancestors.
- I. Kaj and C. F. Mugal, [*The non-equilibrium allele frequency spectrum in a Poisson random field framework*](https://arxiv.org/abs/1512.04925v1), Theoretical Population Biology 111 (2016). In arXiv:1512.04925v1, §3.2, pp. 16–17, (13) and (17) specify the ordinary death and birth rates, with $\gamma=\sigma$.
