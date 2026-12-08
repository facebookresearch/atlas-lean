# Thresholded consensus gamma-centroid estimator

This page asks when the gamma-centroid estimator can be found without dynamic programming, by keeping every coordinate whose marginal probability passes a fixed threshold, for predictive spaces such as pairwise alignments and RNA base pairings.

**Setting.** Many bioinformatics predictions are binary vectors $y \in \mathcal{Y} \subseteq \{0, 1\}^n$: a pairwise alignment (which position pairs are aligned), an RNA secondary structure (which base pairs form), a tree topology (which splits are present). Here $n$ is the number of coordinates and $\mathcal{Y}$ is the predictive space of allowed predictions. Given data $D$ and a posterior distribution $p(\theta \mid D)$ on $\mathcal{Y}$, where $\theta \in \mathcal{Y}$ is the unknown true value, a **maximum expected gain (MEG) estimator** for a gain function $G(\theta, y)$ maximizes $\mathbb{E}_{\theta \mid D}[G(\theta, y)]$ over $y \in \mathcal{Y}$. The bracket $[\cdot]$ is 1 when the condition inside it holds and 0 otherwise. For $\gamma > 0$, the $\gamma$-centroid estimator is the MEG estimator for the gain

$$G_\gamma(\theta, y) = \sum_{i=1}^{n} \bigl(\gamma [\theta_i = 1][y_i = 1] + [\theta_i = 0][y_i = 0]\bigr).$$

Write $p_i = P(\theta_i = 1 \mid D)$ for the marginal probabilities (alignment or base-pairing probabilities). $\mathcal{Y}$ is closed under switching any coordinate from 1 to 0 when, for every $y \in \mathcal{Y}$ and every $i$ with $y_i = 1$, the vector obtained from $y$ by setting $y_i = 0$ is also in $\mathcal{Y}$. $\mathcal{Y}$ is defined by "at most one 1 in each of a family of index sets" when there are index sets $I_1, \dots, I_m \subseteq \{1, \dots, n\}$ with $\mathcal{Y} = \{y \in \{0, 1\}^n : \sum_{i \in I_k} y_i \le 1 \text{ for } k = 1, \dots, m\}$. The consensus estimator is the vector $\hat{y} \in \{0, 1\}^n$ that sets each coordinate by its own threshold test, $\hat{y}_i = [p_i > \frac{1}{\gamma + 1}]$.

**Theorem.** Suppose $\mathcal{Y}$ is closed under switching any coordinate from 1 to 0. If moreover $\mathcal{Y}$ is defined by "at most one 1 in each of a family of index sets" (as for alignments and pseudoknot-free or general base pairings) and $0 < \gamma \le 1$, the consensus estimator $\hat{y}_i = [p_i > \frac{1}{\gamma + 1}]$ lies in $\mathcal{Y}$ and is a $\gamma$-centroid estimator (the only one when no $p_i$ equals $\frac{1}{\gamma + 1}$).

## Depends on

- [Base-pair probability](../../mccaskill-partition-function-for-rna-folding/pair-prob.md)

## Proof depends on

- [Gamma-centroid expected gain and threshold sum](gamma-centroid-expected-gain-and-threshold-sum.md)

## Expansion

When $\gamma \le 1$ the threshold is at least $1/2$, and two coordinates in the same exclusion set cannot both have probability above $1/2$, so thresholding alone already gives a feasible prediction.

## Sources

- M. Hamada, H. Kiryu, W. Iwasaki, K. Asai, "Generalized centroid estimators in bioinformatics",
  PLoS ONE 6 (2011) e16450, Corollary 1,
  <https://doi.org/10.1371/journal.pone.0016450> (PMC3041832).
