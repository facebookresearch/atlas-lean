# Minimal sufficiency of causal states

For a stationary finite-alphabet process with finite causal-state space $\mathcal{S}$, the causal-state map $\varepsilon$ is a minimal sufficient statistic for future prediction: it preserves all predictive information, minimizes state entropy $H[\mathcal{S}] \le H[\mathcal{R}]$ among all prescient partitions $\mathcal{R}$, and is unique up to relabeling.

## Statement

Let $(S_t)_{t \in \mathbb{Z}}$ be a stationary process over a finite alphabet $\mathcal{A}$ whose causal-state space $\mathcal{S} = \varepsilon(\mathcal{A}^{\mathbb{Z}_{<0}})$ is finite. Call a measurable function $\eta : \mathcal{A}^{\mathbb{Z}_{<0}} \to \mathcal{R}$ (onto a finite or countable state space $\mathcal{R}$ with $H[\mathcal{R}] < \infty$) **prescient** (sufficient for future prediction) if $\overrightarrow{S}_0$ is conditionally independent of $\overleftarrow{S}_0$ given $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$, equivalently if for every finite future horizon $L \ge 1$,

$$
I\bigl(\mathcal{R}_0;\, S_0^{(L)}\bigr) = I\bigl(\overleftarrow{S}_0;\, S_0^{(L)}\bigr),
$$

where $S_0^{(L)} = (S_0, \dots, S_{L-1})$. Then:

1. (**Maximal prescience / sufficiency.**) The causal-state map $\varepsilon$ is prescient: for every $L \ge 1$, $I(\mathcal{S}_0; S_0^{(L)}) = I(\overleftarrow{S}_0; S_0^{(L)})$, and for every measurable rival partition $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$ with countable range,

    $$
    H\bigl[S_0^{(L)} \mid \mathcal{S}_0\bigr] = H\bigl[S_0^{(L)} \mid \overleftarrow{S}_0\bigr] \le H\bigl[S_0^{(L)} \mid \mathcal{R}_0\bigr].
    $$

2. (**Minimality of statistical complexity.**) For every prescient rival partition $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$, the causal state $\mathcal{S}_0$ is a measurable function of $\mathcal{R}_0$ almost surely, so

    $$
    C_\mu = H[\mathcal{S}_0] \le H[\mathcal{R}_0].
    $$

3. (**Uniqueness.**) Equality $H[\mathcal{R}_0] = C_\mu$ holds for a prescient rival $\mathcal{R}_0$ if and only if there is an almost-sure bijection between $\mathcal{R}_0$ and $\mathcal{S}_0$. Moreover, the causal-state sequence $(\mathcal{S}_t)_{t \in \mathbb{Z}}$ is a homogeneous finite-state Markov chain.

## Proof idea

By definition of $\sim_\varepsilon$, the conditional law of $S_0^{(L)}$ given $\overleftarrow{S}_0$ equals its conditional law given $\mathcal{S}_0$ a.s., so $\mathcal{S}_0$ is sufficient for every finite future block $S_0^{(L)}$ (and hence by cylinder generation for $\overrightarrow{S}_0$). Conversely, if $\mathcal{R}_0 = \eta(\overleftarrow{S}_0)$ is prescient, then for a.e. pair of pasts $\overleftarrow{s}, \overleftarrow{s}'$ in the same fiber $\eta^{-1}(r)$, both induce the same conditional future law $\mathbb{P}(\overrightarrow{S}_0 \in \cdot \mid \mathcal{R}_0 = r)$, so $\overleftarrow{s} \sim_\varepsilon \overleftarrow{s}'$. Thus $\varepsilon$ factors a.s. through $\eta$ as $\mathcal{S}_0 = f(\mathcal{R}_0)$. By the data-processing property of discrete Shannon entropy, $H[\mathcal{S}_0] = H[f(\mathcal{R}_0)] \le H[\mathcal{R}_0]$, with equality iff $H[\mathcal{R}_0 \mid \mathcal{S}_0] = 0$, i.e., iff $f$ is an a.s. bijection on the support of $\mathcal{R}_0$.

## Depends on

- [Causal-state equivalence and epsilon-machine representation](causal-state-equivalence-and-epsilon-machine.md)
- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

- [Causal-state equivalence and epsilon-machine representation](causal-state-equivalence-and-epsilon-machine.md)
- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Vanishing conditional mutual information iff conditional independence](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information-eq-2.md)

## Sources

- C. R. Shalizi and J. P. Crutchfield, ["Computational mechanics: Pattern and prediction, structure and simplicity"](https://doi.org/10.1023/A:1010388907793), *Journal of Statistical Physics* 104 (2001), no. 3–4, 817–879, Theorems 1–3, Lemma 6 (Markov property), and Lemma 7 (Refinement Lemma).
