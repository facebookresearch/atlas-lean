# Causal states are prescient

For a stationary finite-alphabet process with finitely many causal states, the causal state is a sufficient statistic of the past for predicting the future: for every finite past window and every finite future window, the past block and the future block are conditionally independent given the causal state.

## Statement

Let $(S_t)_{t \in \mathbb{Z}}$ be a stationary process over a finite alphabet $\mathcal{A}$, and let $\kappa$ be a predictive kernel consistent with it (a version of the conditional law of the future $\overrightarrow{S}_0 = (S_t)_{t \ge 0}$ given the past $\overleftarrow{S}_0 = (S_t)_{t < 0}$) with finitely many causal states, the classes of pasts to which $\kappa$ gives the same law. For $L, M \ge 0$, let $p$ be the joint law of the past block $(S_{-1}, \dots, S_{-L})$, the future block $(S_0, \dots, S_{M-1})$ and the causal state $\mathcal{S}_0$ of $\overleftarrow{S}_0$, the events fixing the three being measurable. Then the conditional mutual information of $p$ vanishes:

$$
I\bigl(S_{-1}, \dots, S_{-L};\, S_0, \dots, S_{M-1} \bigm| \mathcal{S}_0\bigr) = 0,
$$

that is, the past block and the future block are conditionally independent given the causal state.

## Remarks

The source's claims beyond the statement above.

- "When we quantify over alternatives to the causal states, we quantify over $\boldsymbol{\mathcal{R}}$." Theorem 1 (Causal States are Maximally Prescient): "For all $\boldsymbol{\mathcal{R}}$ and all $L \in \mathbb{Z}^+$, $H[\overrightarrow{S}^L \mid \mathcal{R}] \ge H[\overrightarrow{S}^L \mid \mathcal{S}]$." (Shalizi and Crutchfield, Section V, Theorem 1, Eq. (21), as numbered in the authors' copy of 4 January 2001.)
- Corollary 1 (Causal States Are Sufficient Statistics), proof: "for all $L \in \mathbb{Z}^+$, $I[\overrightarrow{S}^L; \mathcal{S}] = I[\overrightarrow{S}^L; \overleftarrow{S}]$" (Shalizi and Crutchfield, Section V, Eq. (23), as numbered in the authors' copy of 4 January 2001).

## Sources

- C. R. Shalizi and J. P. Crutchfield, ["Computational mechanics: Pattern and prediction, structure and simplicity"](https://doi.org/10.1023/A:1010388907793), *Journal of Statistical Physics* 104 (2001), no. 3–4, 817–879, Theorem 1 and Corollary 1.
