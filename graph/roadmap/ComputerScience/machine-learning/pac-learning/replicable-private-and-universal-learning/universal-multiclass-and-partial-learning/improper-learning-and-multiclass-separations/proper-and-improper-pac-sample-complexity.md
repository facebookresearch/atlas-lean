# Proper and improper PAC learners and sample complexity

A proper learner for a hypothesis class $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ must always output a predictor inside $\mathcal{H}$, whereas an improper learner may output any measurable predictor $\mathcal{X} \to \mathcal{Y}$; their respective sample complexities can diverge by logarithmic or unbounded factors.

Let $\mathcal{X}$ be a measurable domain, let $\mathcal{Y}$ be a label space (possibly infinite), let $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ be a nonempty hypothesis class, and let $\ell : \mathcal{Y} \times \mathcal{Y} \to [0, \infty)$ be a measurable loss function (canonically the $0$–$1$ loss $\mathbf{1}\{\hat{y} \ne y\}$). A **learner** $\mathcal{A}$ maps finite labeled samples $S \in (\mathcal{X} \times \mathcal{Y})^n$ (for $n \ge 1$) to measurable predictors $\mathcal{A}(S) : \mathcal{X} \to \mathcal{Y}$ (possibly randomized):

- $\mathcal{A}$ is **proper** for $\mathcal{H}$ if $\mathcal{A}(S) \in \mathcal{H}$ for every sample $S$ (almost surely if randomized).
- $\mathcal{A}$ is **improper** if $\mathcal{A}(S)$ may lie outside $\mathcal{H}$ in $\mathcal{Y}^{\mathcal{X}}$.

For accuracy $\varepsilon \in (0, 1)$ and failure probability $\delta \in (0, 1)$, the **improper realizable sample complexity** $m_{\mathcal{H}}(\varepsilon, \delta)$ is the smallest $n \in \mathbb{N}$ for which some learner $\mathcal{A}$ satisfies $\mathbb{P}_{S \sim D^n}(L_D(\mathcal{A}(S)) > \varepsilon) \le \delta$ for every $\mathcal{H}$-realizable distribution $D$ (and $\infty$ if no such $n$ exists). Restricting the infimum to proper learners yields the **proper realizable sample complexity** $m_{\mathcal{H}}^{\mathrm{prop}}(\varepsilon, \delta) \ge m_{\mathcal{H}}(\varepsilon, \delta)$; analogous definitions hold in the agnostic setting.

## Depends on

- [Learners and proper outputs for a general loss](../../../agnostic-pac-learning-and-uniform-convergence/learners-and-proper-outputs.md)
- [Agnostic PAC learnability with one learner for all sample sizes](../../../agnostic-pac-learning-and-uniform-convergence/agnostic-pac-sample-complexity.md)
- [The realizable distribution family](../../../sample-complexity-dimensions-compression-and-occam-bounds/occam-bound-for-consistent-learners/realizable-family.md)

## Proof depends on

None.

## Sources

- A. Daniely and S. Shalev-Shwartz, *Optimal learners for multiclass problems*, Proceedings of the 27th Conference on Learning Theory (COLT 2014), PMLR 35, 287–316, Section 2. <https://proceedings.mlr.press/v35/daniely14b.html>
- O. Bousquet, S. Hanneke, S. Moran, and N. Zhivotovskiy, *Proper learning, Helly number, and an optimal SVM bound*, Proceedings of the 33rd Conference on Learning Theory (COLT 2020), PMLR 125, 582–609, Section 2. <https://proceedings.mlr.press/v125/bousquet20a.html>
