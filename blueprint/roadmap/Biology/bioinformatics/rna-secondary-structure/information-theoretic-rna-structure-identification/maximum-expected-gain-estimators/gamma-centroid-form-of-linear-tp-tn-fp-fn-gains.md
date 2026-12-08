# Gamma-centroid form of linear TP, TN, FP, FN gains

This page asks which estimator maximizes the expected value of a gain that rewards true predictions and penalizes false predictions with fixed positive weights, when predictions are binary vectors such as pairwise alignments or RNA secondary structures.

**Setting.** Many bioinformatics predictions are binary vectors $y \in \mathcal{Y} \subseteq \{0, 1\}^n$: a pairwise alignment (which position pairs are aligned), an RNA secondary structure (which base pairs form), a tree topology (which splits are present). Here $n$ is the number of coordinates and $\mathcal{Y}$ is the predictive space of allowed predictions. Given data $D$ and a posterior distribution $p(\theta \mid D)$ on $\mathcal{Y}$ (from a pair HMM, a stochastic context-free grammar, an energy model, or MCMC samples), where $\theta \in \mathcal{Y}$ is the unknown true value, a **maximum expected gain (MEG) estimator** for a gain function $G(\theta, y)$ maximizes $\mathbb{E}_{\theta \mid D}[G(\theta, y)]$ over $y \in \mathcal{Y}$. The bracket $[\cdot]$ is 1 when the condition inside it holds and 0 otherwise. The numbers of true positives, true negatives, false positives and false negatives of a prediction $y$ against $\theta$ are

$$\mathrm{TP}(\theta, y) = \sum_{i=1}^{n} [\theta_i = 1][y_i = 1], \quad \mathrm{TN}(\theta, y) = \sum_{i=1}^{n} [\theta_i = 0][y_i = 0],$$

$$\mathrm{FP}(\theta, y) = \sum_{i=1}^{n} [\theta_i = 0][y_i = 1], \quad \mathrm{FN}(\theta, y) = \sum_{i=1}^{n} [\theta_i = 1][y_i = 0].$$

For $\gamma > 0$, the $\gamma$-centroid estimator is the MEG estimator for the gain

$$G_\gamma(\theta, y) = \gamma \cdot \mathrm{TP}(\theta, y) + \mathrm{TN}(\theta, y) = \sum_{i=1}^{n} \bigl(\gamma [\theta_i = 1][y_i = 1] + [\theta_i = 0][y_i = 0]\bigr);$$

$\gamma = 1$ is the centroid estimator, the MEG estimator for the number of correctly predicted coordinates, equivalently the minimizer of expected Hamming loss.

Fix four positive real constants. $\alpha_1 > 0$ is the weight given to each true positive. $\alpha_2 > 0$ is the weight given to each true negative. $\alpha_3 > 0$ is the penalty for each false positive. $\alpha_4 > 0$ is the penalty for each false negative. With these constants, the linear gain is

$$G_\alpha(\theta, y) = \alpha_1 \mathrm{TP}(\theta, y) + \alpha_2 \mathrm{TN}(\theta, y) - \alpha_3 \mathrm{FP}(\theta, y) - \alpha_4 \mathrm{FN}(\theta, y).$$

**Theorem.** For the constants $\alpha_1, \alpha_2, \alpha_3, \alpha_4 > 0$ defined above, the MEG estimator for $\alpha_1 \mathrm{TP} + \alpha_2 \mathrm{TN} - \alpha_3 \mathrm{FP} - \alpha_4 \mathrm{FN}$ is the $\gamma$-centroid estimator with $\gamma = \frac{\alpha_1 + \alpha_4}{\alpha_2 + \alpha_3}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Because sensitivity, positive predictive value, MCC and F-score are functions of TP, TN, FP and FN, tuning $\gamma$ trades sensitivity against PPV within a single principled family, unlike ad hoc maximum-expected-accuracy scores that weight these counts with a bias.

## Sources

- M. Hamada, H. Kiryu, W. Iwasaki, K. Asai, "Generalized centroid estimators in bioinformatics",
  PLoS ONE 6 (2011) e16450, Definition 7 and Theorem 2,
  <https://doi.org/10.1371/journal.pone.0016450> (PMC3041832).
