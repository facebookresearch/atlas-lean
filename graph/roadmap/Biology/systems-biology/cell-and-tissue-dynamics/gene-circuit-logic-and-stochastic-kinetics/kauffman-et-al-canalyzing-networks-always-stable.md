# Kauffman-Peterson-Samuelsson-Troein theorem: random networks with nested canalyzing rules are always stable

Random Boolean networks whose nodes use nested canalyzing rules with nonzero bias are in the ordered, stable phase for every in-degree distribution that puts weight on at least two inputs, because perturbations shrink on average.

Let random Boolean networks have in-degrees drawn from a distribution $P(K)$ on $K\ge1$ with finite mean and $\sum_{K\ge2}P(K)>0$, and let each node with $K$ inputs use a random nested canalyzing function from the source's ensemble with nonzero bias parameter. In the annealed approximation, let $S_K$ be the expected number of inputs of such a rule whose flip changes its output, the inputs being drawn from the network's equilibrium input distribution as in the source.

**Theorem (Kauffman, Peterson, Samuelsson and Troein, 2004).** Under the hypotheses above, one has $S_1=1$ and $S_K<1$ for every $K\ge2$, so the average sensitivity is below one and the network is in the ordered phase:

$$
S_1=1,\qquad S_K<1\ \ (K\ge2),\qquad \bar S=\sum_{K\ge1}P(K)\,S_K<1 .
$$

With zero bias $S_K=1$ for every $K$ and the network is critical, and a point mass at $K=1$ gives $\bar S=1$; both cases are excluded by the hypotheses. The sensitivities use the equilibrium input distribution of the annealed network, not the uniform distribution of a standard Derrida plot.

## Depends on

None.

## Proof depends on

- [Activities and average sensitivity of Boolean nested canalizing functions](../../../../Biology/systems-biology/gene-regulatory-network-dynamics/canalizing-boolean-networks/sensitivity-of-nested-canalizing-functions/activities-and-average-sensitivity-of-boolean-nested-canalizing-functions.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nested canalyzing Boolean functions, the bias parameter and their activities.
2. Annealed approximation, equilibrium input distribution and the Derrida map; slope at the origin equals average sensitivity.
3. Computation of S_K for random nested canalyzing rules, with S_1=1 and S_K<1 for K at least 2.
4. Stability for all admissible in-degree distributions and comparison with random rules.

## Sources

- [S. Kauffman, C. Peterson, B. Samuelsson and C. Troein, *Genetic networks with canalyzing Boolean rules are always stable*, Proceedings of the National Academy of Sciences USA 101(49) (2004), 17102-17107.](https://doi.org/10.1073/pnas.0407783101)
