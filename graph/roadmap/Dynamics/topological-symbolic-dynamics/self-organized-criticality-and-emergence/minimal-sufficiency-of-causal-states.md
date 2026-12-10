# Minimality of causal states among prescient statistics

For a stationary finite-alphabet process with finitely many causal states, the causal state is a function of every prescient statistic, so it has the least entropy among them.

## Statement

Let $(S_t)_{t \in \mathbb{Z}}$ be a stationary process over a finite alphabet $\mathcal{A}$ whose causal-state space $\mathcal{S} = \varepsilon(\mathcal{A}^{\mathbb{Z}_{<0}})$ is finite. Call a measurable function $\eta : \mathcal{A}^{\mathbb{Z}_{<0}} \to \mathcal{R}$ (onto a finite or countable state space $\mathcal{R}$ with $H[\mathcal{R}] < \infty$) **prescient** (sufficient for future prediction) if $\overrightarrow{S}_0$ is conditionally independent of $\overleftarrow{S}_0$ given $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$, equivalently if for every finite future horizon $L \ge 1$,

$$
I\bigl(\mathcal{R}_0;\, S_0^{(L)}\bigr) = I\bigl(\overleftarrow{S}_0;\, S_0^{(L)}\bigr),
$$

where $S_0^{(L)} = (S_0, \dots, S_{L-1})$. Then for every prescient rival partition $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$, the causal state $\mathcal{S}_0$ is a measurable function of $\mathcal{R}_0$ almost surely, so

$$
C_\mu = H[\mathcal{S}_0] \le H[\mathcal{R}_0].
$$

## Proof idea

If if $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$ is prescient, then for a.e. pair of pasts $\overleftarrow{s}, \overleftarrow{s}'$ in the same fiber $\eta^{-1}(r)$, both induce the same conditional future law $\mathbb{P}(\overrightarrow{S}_0 \in \cdot \mid \mathcal{R}_0 = r)$, so $\overleftarrow{s} \sim_\varepsilon \overleftarrow{s}'$. Thus $\varepsilon$ factors a.s. through $\eta$ as $\mathcal{S}_0 = f(\mathcal{R}_0)$. By the data-processing property of discrete Shannon entropy, $H[\mathcal{S}_0] = H[f(\mathcal{R}_0)] \le H[\mathcal{R}_0]$.

## Depends on

- [Causal-state equivalence and epsilon-machine representation](causal-state-equivalence-and-epsilon-machine.md)
- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

- [Causal-state equivalence and epsilon-machine representation](causal-state-equivalence-and-epsilon-machine.md)
- [Causal states are prescient](causal-states-are-prescient.md)

## Sources

- C. R. Shalizi and J. P. Crutchfield, ["Computational mechanics: Pattern and prediction, structure and simplicity"](https://doi.org/10.1023/A:1010388907793), *Journal of Statistical Physics* 104 (2001), no. 3–4, 817–879, Theorem 2 and Lemma 7 (Refinement Lemma).
