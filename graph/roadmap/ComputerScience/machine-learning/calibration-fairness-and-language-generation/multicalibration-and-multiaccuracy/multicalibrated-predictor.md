# Multicalibrated predictors

Let $D$ be a distribution over $X \times \{0,1\}$ with Bayes predictor $p^*(x) = \mathbb{E}[y \mid x]$, let $p : X \to [0,1]$ be a predictor, and let $\mathcal{C}$ be a collection of functions $c : X \to [-1,1]$ (indicators of subpopulations being the main example). Assume $p$ takes finitely many values. Take $\alpha\ge 0$. The following is the finite-range form of Gopalan, Hu, Kim, Reingold and Wieder's Definition 5. The predictor $p$ is **$\alpha$-multicalibrated** with respect to $\mathcal{C}$ if

$$
\sum_{v \in \mathrm{range}(p)} \Big| \mathbb{E}_{(x,y) \sim D}\big[c(x)\,(y - v)\,\mathbf{1}[p(x) = v]\big] \Big| \le \alpha \quad \text{for every } c \in \mathcal{C},
$$

that is, $p$ is multiaccurate with respect to $\mathcal{C}$ on every level set of $p$ simultaneously, with the errors on the level sets added up. Taking $\mathcal{C} = \{1\}$ recovers (weighted $\ell_1$) calibration $\mathbb{E}\,\big|\mathbb{E}[y \mid p(x)] - p(x)\big| \le \alpha$; other common variants bound the per-level error relative to $\Pr[p(x) = v]$ or use the $\ell_\infty$ maximum over levels. A relative per-level bound $|\mathbb{E}[c(x)(y - v) \mid p(x) = v]| \le \alpha$ for every level implies the sum above is at most $\alpha$, and the maximum over levels of the summands is within a factor $|\mathrm{range}(p)|$ of their sum. The converse to the relative variant holds only above a mass cutoff: the sum bound $\alpha$ gives relative error at most $\alpha/\eta$ on each level with $\Pr[p(x) = v] \ge \eta$ and nothing on lighter levels, since a level of mass $\eta$ can have relative error $1$ while contributing only $\eta$ to the sum; relative definitions, such as that of Hébert-Johnson, Kim, Reingold and Rothblum, therefore exempt level sets of small mass.

## Remarks

The source's claims beyond the statement above. Hébert-Johnson, Kim, Reingold and Rothblum require calibration on each designated subset: after omitting at most an $\alpha$-fraction of the subset, each retained prediction level has mean error at most $\alpha$ in absolute value. Their discretized variant tests only bins of sufficient mass (arXiv:1711.08513v2, Definitions 2.2, 2.6 and 2.9). Gopalan, Kalai, Reingold, Sharan and Wieder bound the absolute covariance of $c(x)$ and $y$ within each part of a partition; their approximate variant averages those absolute covariances, weighted by the probabilities of the parts (*Omnipredictors*, ITCS 2022, §5.1, Definitions 8 and 9; arXiv:2109.05389v1, Definitions 5.2 and 5.3).

## Depends on

- [Multiaccurate predictors](multiaccurate-predictor.md)

## Sources

- U. Hebert-Johnson, M. P. Kim, O. Reingold, G. N. Rothblum, "Multicalibration: Calibration for the (Computationally-Identifiable) Masses", ICML (2018), arXiv:1711.08513v2.
- P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan, U. Wieder, "Omnipredictors", ITCS (2022), arXiv:2109.05389v1.
- P. Gopalan, L. Hu, M. P. Kim, O. Reingold, U. Wieder, "Loss Minimization Through the Lens of Outcome Indistinguishability", ITCS (2023), LIPIcs 251, 60:1–60:20, Section 3, Definition 5 (p. 60:14), <https://doi.org/10.4230/LIPIcs.ITCS.2023.60>.
