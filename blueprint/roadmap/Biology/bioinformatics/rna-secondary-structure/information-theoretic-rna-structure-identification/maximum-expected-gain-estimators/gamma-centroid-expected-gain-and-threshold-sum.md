# Gamma-centroid expected gain and threshold sum

This page writes the posterior expected gain of the gamma-centroid estimator in terms of marginal probabilities, and asks what this implies about which coordinates the estimator predicts, when predictions are binary vectors such as alignments or RNA secondary structures.

**Setting.** Many bioinformatics predictions are binary vectors $y \in \mathcal{Y} \subseteq \{0, 1\}^n$: a pairwise alignment (which position pairs are aligned), an RNA secondary structure (which base pairs form), a tree topology (which splits are present). Here $n$ is the number of coordinates and $\mathcal{Y}$ is the predictive space of allowed predictions. Given data $D$ and a posterior distribution $p(\theta \mid D)$ on $\mathcal{Y}$, where $\theta \in \mathcal{Y}$ is the unknown true value, a **maximum expected gain (MEG) estimator** for a gain function $G(\theta, y)$ maximizes $\mathbb{E}_{\theta \mid D}[G(\theta, y)]$ over $y \in \mathcal{Y}$. The bracket $[\cdot]$ is 1 when the condition inside it holds and 0 otherwise. For $\gamma > 0$, the $\gamma$-centroid estimator is the MEG estimator for the gain

$$G_\gamma(\theta, y) = \sum_{i=1}^{n} \bigl(\gamma [\theta_i = 1][y_i = 1] + [\theta_i = 0][y_i = 0]\bigr).$$

Write $p_i = P(\theta_i = 1 \mid D)$ for the marginal probabilities (alignment or base-pairing probabilities). $\mathcal{Y}$ is closed under switching any coordinate from 1 to 0 when, for every $y \in \mathcal{Y}$ and every $i$ with $y_i = 1$, the vector obtained from $y$ by setting $y_i = 0$ is also in $\mathcal{Y}$. A prediction $y$ includes coordinate $i$ when $y_i = 1$.

**Theorem.** $\mathbb{E}[G_\gamma(\theta, y) \mid D] = \sum_{i} \bigl((\gamma + 1) p_i - 1\bigr) y_i + \mathrm{const}$, where $\mathrm{const}$ does not depend on $y$. Hence the $\gamma$-centroid estimator maximizes $\sum_{i : y_i = 1} \bigl(p_i - \frac{1}{\gamma + 1}\bigr)$ over $y \in \mathcal{Y}$; if $\mathcal{Y}$ is closed under switching any coordinate from 1 to 0, no $\gamma$-centroid estimator includes a coordinate with $p_i < \frac{1}{\gamma + 1}$.

## Depends on

- [Base-pair probability](../../mccaskill-partition-function-for-rna-folding/pair-prob.md)

## Proof depends on

None.

## Expansion

The expected gain is linear in $y$ with coefficient $(\gamma + 1)p_i - 1$ on coordinate $i$, because the TN term contributes $1 - p_i$ when $y_i = 0$ and the TP term $\gamma p_i$ when $y_i = 1$. Coordinates with negative coefficient are never worth predicting, and deleting positives keeps a prediction feasible, so the optimization reduces to a weighted problem over the coordinates above the threshold, solved by Needleman-Wunsch-type or Nussinov-type dynamic programming on the marginal probability matrix.

## Sources

- M. Hamada, H. Kiryu, W. Iwasaki, K. Asai, "Generalized centroid estimators in bioinformatics",
  PLoS ONE 6 (2011) e16450, Eq. (7) and Theorem 3,
  <https://doi.org/10.1371/journal.pone.0016450> (PMC3041832).
