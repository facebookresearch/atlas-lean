# Causal states are prescient

For a stationary finite-alphabet process with finitely many causal states, the causal state is a sufficient statistic of the past for predicting the future: for every finite past window and every finite future window, the past block and the future block are conditionally independent given the causal state.

## Statement

Let $(S_t)_{t \in \mathbb{Z}}$ be a stationary process over a finite alphabet $\mathcal{A}$ whose causal-state space $\mathcal{S} = \varepsilon(\mathcal{A}^{\mathbb{Z}_{<0}})$ is finite. Call a measurable function $\eta : \mathcal{A}^{\mathbb{Z}_{<0}} \to \mathcal{R}$ (onto a finite or countable state space $\mathcal{R}$ with $H[\mathcal{R}] < \infty$) **prescient** (sufficient for future prediction) if $\overrightarrow{S}_0$ is conditionally independent of $\overleftarrow{S}_0$ given $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$, equivalently if for every finite future horizon $L \ge 1$,

$$
I\bigl(\mathcal{R}_0;\, S_0^{(L)}\bigr) = I\bigl(\overleftarrow{S}_0;\, S_0^{(L)}\bigr),
$$

where $S_0^{(L)} = (S_0, \dots, S_{L-1})$. Then the causal-state map $\varepsilon$ is prescient: for every $L \ge 1$, $I(\mathcal{S}_0; S_0^{(L)}) = I(\overleftarrow{S}_0; S_0^{(L)})$, and for every measurable rival partition $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$ with countable range,

$$
H\bigl[S_0^{(L)} \mid \mathcal{S}_0\bigr] = H\bigl[S_0^{(L)} \mid \overleftarrow{S}_0\bigr] \le H\bigl[S_0^{(L)} \mid \mathcal{R}_0\bigr].
$$

## Proof idea

By definition of $\sim_\varepsilon$, the conditional law of $S_0^{(L)}$ given $\overleftarrow{S}_0$ equals its conditional law given $\mathcal{S}_0$ a.s., so $\mathcal{S}_0$ is sufficient for every finite future block $S_0^{(L)}$ (and hence by cylinder generation for $\overrightarrow{S}_0$).

## Expansion

Statement prerequisites:

- [Causal-state equivalence and epsilon-machine representation](causal-state-equivalence-and-epsilon-machine.md)
- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

Proof prerequisites:

- [Causal-state equivalence and epsilon-machine representation](causal-state-equivalence-and-epsilon-machine.md)
- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Vanishing conditional mutual information iff conditional independence](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information-eq-2.md)

## Sources

- C. R. Shalizi and J. P. Crutchfield, ["Computational mechanics: Pattern and prediction, structure and simplicity"](https://doi.org/10.1023/A:1010388907793), *Journal of Statistical Physics* 104 (2001), no. 3–4, 817–879, Theorem 1.
