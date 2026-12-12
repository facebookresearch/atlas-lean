# Consistency of multiclass classification methods

Tewari and Bartlett characterized when minimizing a multiclass surrogate loss leads to Bayes-consistent classification, through a geometric condition on the set of attainable loss vectors and the prediction rule.

**Theorem (Tewari–Bartlett, 2007).** Let $K \ge 2$, let $\mathcal{C} \subseteq \mathbb{R}^K$ be a set of score vectors, let $\mathcal{C}$ be Borel and $\Psi : \mathcal{C} \to [0, \infty)^K$ a Borel measurable map giving the loss vector $\Psi(f) = (\Psi_1(f), \ldots, \Psi_K(f))$, where $\Psi_y(f)$ is the surrogate loss of scores $f$ when the true label is $y$, and let predictions be made by $\mathrm{pred}(f) = \min\arg\max_k f_k$ (ties broken toward the smallest index). Let $\mathcal{S} = \{\Psi(f) : f \in \mathcal{C}\}$ and, for each $k$, $\mathcal{S}_k = \{\Psi(f) : f \in \mathcal{C},\ \mathrm{pred}(f) = k\}$. Call $\Psi$ classification-calibrated if for every probability vector $p \in \Delta_K$ and every $k$ with $p_k < \max_j p_j$,

$$
\inf_{z \in \overline{\mathcal{S}_k}}\langle p, z \rangle > \inf_{z \in \mathcal{S}}\langle p, z \rangle .
$$

Then the following are equivalent: (i) $\Psi$ is classification-calibrated; (ii) for every distribution on $\mathcal{X} \times [K]$ and every sequence of measurable $f_n : \mathcal{X} \to \mathcal{C}$, if $\mathbb{E}\,\Psi_Y(f_n(X)) \to \inf_f\mathbb{E}\,\Psi_Y(f(X))$ (infimum over measurable $f$), then the misclassification risk of $\mathrm{pred}\circ f_n$ tends to the Bayes risk. Applied to examples: the multiclass SVM of Lee, Lin and Wahba (with the sum-to-zero constraint on scores) is calibrated, while the Weston–Watkins and Crammer–Singer hinge losses are not.

## Expansion

The pointwise excess surrogate risk at $x$ with conditional class probabilities $p$ is $\langle p, \Psi(f(x)) \rangle - \inf_{z \in \mathcal{S}}\langle p, z \rangle$. Calibration gives a positive gap whenever the predicted class is suboptimal; tracking the attainable loss vectors separately for each predicted class $k$ (the sets $\mathcal{S}_k$) is necessary because two score vectors can have the same loss vector but different predictions. First, the infimum of the surrogate risk over measurable $f$ equals $\mathbb{E}\inf_{z \in \mathcal{S}}\langle p(X), z \rangle$, where $p(x)$ is the conditional class distribution: since $\mathcal{S} \subseteq \mathbb{R}^K$ is separable, choose scores $f_1, f_2, \ldots \in \mathcal{C}$ whose loss vectors are dense in $\mathcal{S}$, and for each $n$ let $f(x)$ be the first $f_j$ with $\langle p(x), \Psi(f_j) \rangle \le \inf_{z \in \mathcal{S}}\langle p(x), z \rangle + 1/n$, a measurable selection. For (i) ⇒ (ii), the pointwise excess surrogate risks $e_n(x) = \langle p(x), \Psi(f_n(x)) \rangle - \inf_{\mathcal{S}}\langle p(x), \cdot \rangle \ge 0$ tend to $0$ in $L^1$, so every subsequence has a further subsequence with $e_n(x) \to 0$ almost everywhere. At such $x$, calibration (finitely many classes $k$, each with a strict gap) forces $\mathrm{pred}(f_n(x))$ to be a maximizer of $p(x)$ for all large $n$, so the conditional excess classification risk tends to $0$; dominated convergence and the subsequence principle give (ii). No uniform compactness step is needed. For (ii) ⇒ (i), a violation of calibration at some $p$ gives a distribution concentrated on a single $x$ with conditional law $p$ and a sequence of scores approaching the surrogate infimum while predicting a suboptimal class.

Key unstated prerequisites needed before this node is ready for formalization:

- Attainable loss vectors per predicted class and the calibration condition with fixed tie-breaking.
- Compactness of the probability simplex and uniform calibration functions.
- Measurable near-optimal selectors for conditional surrogate risks.

## Depends on

- [Classification calibration of convex margin surrogates](classification-calibration-of-convex-margin-surrogates.md)

## Proof depends on

- [Classification calibration of convex margin surrogates](classification-calibration-of-convex-margin-surrogates.md)
- [Statistical behavior and consistency of classification via convex risk minimization](convex-surrogate-excess-risk-bounds.md)

## Sources

- A. Tewari and P. L. Bartlett, "On the consistency of multiclass classification methods", Journal of Machine Learning Research 8 (2007), 1007–1025, [jmlr.org](https://jmlr.org/papers/v8/tewari07a.html) (characterization theorem of multiclass consistency and its examples).
