# Lower bound on global stability for a finite class

Let $X$ be a countable measurable space with measurable singletons and let $H\subseteq\{0,1\}^X$ be finite. Its [Global stability parameter](global-stability-parameter.md) satisfies

$$
\rho(H)\ge\frac{1}{|H|}.
$$

For the empty class both sides are $+\infty$, with $1/0=+\infty$.

## Sources

- `library/CSLibExt/MachineLearning/PACLearning/GlobalStability.lean`, `inv_card_le_globalStabilityParameter`: proof including the empty class.
- Z. Chase, S. Moran and A. Yehudayoff, [*Replicability and Stability in Learning*](https://arxiv.org/pdf/2304.03757v2), arXiv:2304.03757v2 (2023), §2.1, remark after Definition 2, p. 4 (not read; unverified): the finite-class bound, stated without proof. [FOCS 2023 edition, *Stability and Replicability in Learning*](https://doi.org/10.1109/FOCS57990.2023.00148) (not read; unverified).
- M. Bun, R. Livni and S. Moran, [*An Equivalence Between Private Classification and Online Prediction*](https://arxiv.org/pdf/2003.00563v3), arXiv:2003.00563v3 (2021), §1.1.1, remark after Definition 4, p. 5 (not read; unverified): the averaging observation for a learner with finite output class. [FOCS 2020 edition](https://doi.org/10.1109/FOCS46700.2020.00044) (not read; unverified).
