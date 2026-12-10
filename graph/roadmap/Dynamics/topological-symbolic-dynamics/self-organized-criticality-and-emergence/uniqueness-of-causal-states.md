# Uniqueness of the minimal prescient statistic

For a stationary finite-alphabet process with finitely many causal states, a prescient statistic with the entropy of the causal state is the causal state up to an almost-sure relabeling.

## Statement

Let $(S_t)_{t \in \mathbb{Z}}$ be a stationary process over a finite alphabet $\mathcal{A}$ whose causal-state space $\mathcal{S} = \varepsilon(\mathcal{A}^{\mathbb{Z}_{<0}})$ is finite. Call a measurable function $\eta : \mathcal{A}^{\mathbb{Z}_{<0}} \to \mathcal{R}$ (onto a finite or countable state space $\mathcal{R}$ with $H[\mathcal{R}] < \infty$) **prescient** (sufficient for future prediction) if $\overrightarrow{S}_0$ is conditionally independent of $\overleftarrow{S}_0$ given $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$, equivalently if for every finite future horizon $L \ge 1$,

$$
I\bigl(\mathcal{R}_0;\, S_0^{(L)}\bigr) = I\bigl(\overleftarrow{S}_0;\, S_0^{(L)}\bigr),
$$

where $S_0^{(L)} = (S_0, \dots, S_{L-1})$. Then equality $H[\mathcal{R}_0] = C_\mu$ holds for a prescient rival $\mathcal{R}_0$ if and only if there is an almost-sure bijection between $\mathcal{R}_0$ and $\mathcal{S}_0$.

## Proof idea

By the [minimality of causal states](minimal-sufficiency-of-causal-states.md), $\mathcal{S}_0 = f(\mathcal{R}_0)$ almost surely, and $H[\mathcal{R}_0] = H[\mathcal{S}_0] + H[\mathcal{R}_0 \mid \mathcal{S}_0]$, which equals $H[\mathcal{S}_0]$ exactly when $f$ is an almost-sure bijection.

## Depends on

- [Causal-state equivalence and epsilon-machine representation](causal-state-equivalence-and-epsilon-machine.md)
- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

- [Minimality of causal states among prescient statistics](minimal-sufficiency-of-causal-states.md)

## Sources

- C. R. Shalizi and J. P. Crutchfield, ["Computational mechanics: Pattern and prediction, structure and simplicity"](https://doi.org/10.1023/A:1010388907793), *Journal of Statistical Physics* 104 (2001), no. 3–4, 817–879, Theorem 3.
