# Posterior sampling preserves the conditional model law

Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space, $\mathcal H\subseteq\mathcal F$ a sigma-algebra, and $(E,\mathcal E)$ a measurable model space. Let $M^*,M':\Omega\to E$ be measurable random models with the same regular conditional law $K$ given $\mathcal H$: for each $B\in\mathcal E$, $K(\omega,B)$ is a version of both conditional probabilities of membership in $B$ given $\mathcal H$. In particular this holds when $M'$ is drawn from the posterior of $M^*$ given $\mathcal H$.

**Lemma.** For every bounded $\mathcal H\otimes\mathcal E$-measurable function $g:\Omega\times E\to\mathbb R$,

$$
\mathbb E[g(\cdot,M^*)\mid\mathcal H]=\mathbb E[g(\cdot,M')\mid\mathcal H]\quad\text{almost surely}.
$$

The unconditional expectations agree as well. The assertion does not require the two models to be conditionally independent.

## Proof

Both conditional expectations are given by $\int_E g(\omega,x)K(\omega,dx)$. For an indicator of a measurable rectangle this follows by pulling its $\mathcal H$-measurable factor out of the conditional expectation and applying the kernel property to the other factor. The monotone class theorem extends the formula to bounded product-measurable functions. The tower property gives the unconditional identity.

## Proof depends on

- Integration against a regular conditional law, the monotone class theorem, and the tower property of conditional expectation.

## Sources

- I. Osband, D. Russo, and B. Van Roy, *(More) Efficient Reinforcement Learning via Posterior Sampling*, NeurIPS 2013, arXiv:1306.0940v5, §4, Lemma 1 and equation (2), p. 5. <https://arxiv.org/pdf/1306.0940v5>
