# Upper bound on list replicability for a finite class

Let $X$ be a countable measurable space with measurable singletons and let $H\subseteq\{0,1\}^X$ be finite. Its [List replicability number](list-replicability-number.md) satisfies

$$
\mathrm{LR}(H)\le |H|.
$$

For the empty class the list replicability number is zero.

## Sources

- `library/CSLibExt/MachineLearning/PACLearning/GlobalStability.lean`, `listReplicabilityNumber_le_card`: proof including the empty class.
- Z. Chase, S. Moran and A. Yehudayoff, [*Replicability and Stability in Learning*](https://arxiv.org/pdf/2304.03757v2), arXiv:2304.03757v2 (2023), §2.3, remark after Definition 5, p. 5 (not read; unverified): the finite-class bound, stated without proof. [FOCS 2023 edition, *Stability and Replicability in Learning*](https://doi.org/10.1109/FOCS57990.2023.00148) (not read; unverified).
