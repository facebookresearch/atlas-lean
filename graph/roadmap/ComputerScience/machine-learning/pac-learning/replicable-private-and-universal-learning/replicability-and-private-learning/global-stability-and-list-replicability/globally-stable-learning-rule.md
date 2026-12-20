# Global stability of a learning rule on realizable distributions

Let $X$ be a measurable space and $H\subseteq\{0,1\}^X$. For a probability measure $D$ on $X\times\{0,1\}$ write $e_D(h)=D\{(x,y):h(x)\ne y\}$ for the error of a binary hypothesis $h$ and $e_D^*=\inf_{h\in H}e_D(h)$, with $\inf\varnothing=+\infty$. Call $D$ realizable if $e_D^*=0$.

Fix a nonnegative integer $n$, a level $\eta\in[0,+\infty]$ and a deterministic rule $A$ mapping $n$ labelled examples to a binary hypothesis on $X$, not necessarily in $H$. There is no shared random seed. The rule is **$\eta$-globally stable on realizable distributions** if for each realizable $D$ some hypothesis $h_D$ satisfies

$$
D^n\{S:A(S)=h_D\}\ge\eta,
$$

where $D^n$ is the law of $n$ independent examples, with the empty sample for $n=0$. No accuracy condition is imposed on $h_D$. If there is no realizable distribution, the condition is vacuous. Measures of arbitrary sets mean outer measures. On a countable $X$ with measurable singletons all these sets are measurable.

## Remarks

Other pages state the related definitions and finite-class bounds.

- [Global stability parameter](global-stability-parameter.md)
- [List replicability of a learning rule](list-replicable-learning-rule.md)
- [List replicability number](list-replicability-number.md)
- [Agnostic global stability parameter](agnostic-global-stability-parameter.md)
- [Agnostic list replicability number](agnostic-list-replicability-number.md)
- [Lower bound on global stability for a finite class](finite-class-global-stability.md)
- [Upper bound on list replicability for a finite class](finite-class-list-replicability.md)
- [Replicable algorithms with shared randomness](../../../replicable-learning/replicable-algorithms-with-shared-seed.md)

## Sources

- `library/CSLibExt/MachineLearning/PACLearning/GlobalStability.lean`, `IsGloballyStable` and the implementation notes: deterministic rules, binary labels and the restriction to realizable distributions.
- M. Bun, R. Livni and S. Moran, [*An Equivalence Between Private Classification and Online Prediction*](https://arxiv.org/pdf/2003.00563v3), arXiv:2003.00563v3 (2021), §1.1.1, Definition 4, p. 5 (not read; unverified): the condition for a single distribution and a positive level. [FOCS 2020 edition](https://doi.org/10.1109/FOCS46700.2020.00044) (not read; unverified).
- Z. Chase, S. Moran and A. Yehudayoff, [*Replicability and Stability in Learning*](https://arxiv.org/pdf/2304.03757v2), arXiv:2304.03757v2 (2023), §§2.1 and 2.2, Definitions 1 and 3, pp. 3–4 (not read; unverified): stability for every distribution on a countable domain with labels $\pm1$, and the distinction from shared randomness. [FOCS 2023 edition, *Stability and Replicability in Learning*](https://doi.org/10.1109/FOCS57990.2023.00148) (not read; unverified).
