# Larsen–Skou: probabilistic bisimulation through testing

For probabilistic processes, bisimilarity is again testable and logically characterized: two states are bisimilar exactly when no probabilistic modal formula and no randomized test separates them.

**Theorem (Larsen and Skou, 1991).** Let a reactive probabilistic transition system assign, to every state $s$ and action $a$, either no transition or a probability distribution $\mu_{s,a}$ over states. A probabilistic bisimulation is an equivalence $R$ on states such that whenever $s \mathrel{R} t$ and $\mu_{s,a}$ is defined, $\mu_{t,a}$ is defined and $\mu_{s,a}(C) = \mu_{t,a}(C)$ for every $R$-equivalence class $C$; probabilistic bisimilarity is the largest such equivalence. For systems satisfying the minimal deviation assumption, two states are probabilistic bisimilar if and only if they satisfy the same formulas of the probabilistic modal logic with modalities $\langle a \rangle_q \varphi$ asserting that after $a$ the formula $\varphi$ holds with probability at least $q$, and if and only if no randomized test distinguishes them with positive probability.

## Expansion

A formalization needs reactive probabilistic systems, the lifting of a relation to distributions by equality on equivalence classes, probabilistic bisimilarity as a greatest fixed point, the modal logic with its satisfaction relation, and the testing scenario with its observation probabilities.

The logical characterization is proved in two directions: invariance of formulas under bisimilarity by induction on formulas, and separation of non-bisimilar states by constructing a distinguishing formula, which uses the minimal deviation assumption to make the needed probability thresholds rational.

Key unstated prerequisites needed before this node is ready for formalization:

- Reactive probabilistic transition systems and the lifting of equivalences to distributions.
- The probabilistic modal logic with threshold modalities and its satisfaction relation.
- The minimal deviation assumption and the construction of distinguishing formulas and tests.

## Depends on

- [The Hennessy–Milner theorem](../hennessy-milner-logic/hennessy-milner-theorem.md)
- [Hennessy–Milner logic](../hennessy-milner-logic/hennessy-milner-logic.md)

## Proof depends on

- [Strong bisimilarity implies weak bisimilarity](to-hom-weak-bisimilarity.md)
- [The Hennessy–Milner theorem](../hennessy-milner-logic/hennessy-milner-theorem.md)
- [Hennessy–Milner logic](../hennessy-milner-logic/hennessy-milner-logic.md)

## Sources

- K. G. Larsen and A. Skou, Bisimulation through probabilistic testing, Information and Computation 94(1) (1991), 1–28, [https://doi.org/10.1016/0890-5401(91)90030-6](https://doi.org/10.1016/0890-5401(91)90030-6) (main theorems).
