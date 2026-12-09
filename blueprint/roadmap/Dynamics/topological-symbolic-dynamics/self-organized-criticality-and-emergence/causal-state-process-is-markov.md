# The causal-state process is a Markov chain

For a stationary finite-alphabet process with finitely many causal states, the sequence of causal states is a homogeneous finite-state Markov chain.

## Statement

Let $(S_t)_{t \in \mathbb{Z}}$ be a stationary process over a finite alphabet $\mathcal{A}$ whose causal-state space $\mathcal{S} = \varepsilon(\mathcal{A}^{\mathbb{Z}_{<0}})$ is finite. Call a measurable function $\eta : \mathcal{A}^{\mathbb{Z}_{<0}} \to \mathcal{R}$ (onto a finite or countable state space $\mathcal{R}$ with $H[\mathcal{R}] < \infty$) **prescient** (sufficient for future prediction) if $\overrightarrow{S}_0$ is conditionally independent of $\overleftarrow{S}_0$ given $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$, equivalently if for every finite future horizon $L \ge 1$,

$$
I\bigl(\mathcal{R}_0;\, S_0^{(L)}\bigr) = I\bigl(\overleftarrow{S}_0;\, S_0^{(L)}\bigr),
$$

where $S_0^{(L)} = (S_0, \dots, S_{L-1})$. Then the causal-state sequence $(\mathcal{S}_t)_{t \in \mathbb{Z}}$ is a homogeneous finite-state Markov chain.

## Proof idea

The next causal state is determined by the current causal state and the next symbol, whose conditional law given the past depends only on the current causal state.

## Depends on

- [Causal-state equivalence and epsilon-machine representation](causal-state-equivalence-and-epsilon-machine.md)

## Proof depends on

- [Causal-state equivalence and epsilon-machine representation](causal-state-equivalence-and-epsilon-machine.md)
- [Causal states are prescient](causal-states-are-prescient.md)

## Sources

- C. R. Shalizi and J. P. Crutchfield, ["Computational mechanics: Pattern and prediction, structure and simplicity"](https://doi.org/10.1023/A:1010388907793), *Journal of Statistical Physics* 104 (2001), no. 3–4, 817–879, Lemma 6.
