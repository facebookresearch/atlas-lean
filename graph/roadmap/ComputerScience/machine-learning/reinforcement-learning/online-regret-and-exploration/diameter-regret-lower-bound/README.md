# Regret lower bound for a given diameter

The lower bound of Jaksch, Ortner and Auer on the expected regret of every learning algorithm in an MDP of diameter at most $D$, and the steps of its proof: two-state MDPs joined by a tree of actions, a change of measure for visit counts with the relative-entropy inequality behind it, and the bound for the merged two-state MDP.

- [Two-state and composite MDPs for the diameter lower bound](lower-bound-mdps-for-a-given-diameter.md)
- [Size, diameter and optimal average reward of the lower-bound MDPs](size-and-diameter-of-the-lower-bound-mdps.md)
- [Merging the start states makes the lower-bound MDP easier to learn](merging-the-start-states-of-the-lower-bound-mdp.md)
- [Quadratic bound on a two-point relative entropy](binary-relative-entropy-quadratic-bound.md)
- [Change of measure for visit counts in the two-state MDP](visit-count-change-of-measure-two-state-mdp.md)
- [Regret lower bound in the merged two-state MDP](regret-lower-bound-merged-two-state-mdp.md)
- [Regret lower bound for MDPs of diameter at most D](regret-lower-bound-for-diameter-at-most-d.md)

Status (12 December 2026): no settled source is known for the regret lower bound in the form printed as Theorem 5 of T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), Section 2, p. 1567: expected regret at least $0.015\sqrt{DSAT}$ for an MDP with exactly $S$ states, $A$ actions and diameter $D$, from every initial state. Nor is one known for the case $D < 12$, which footnote 11 of that paper (Section 6, p. 1582) treats only in a sketch. The proof in its Section 6 establishes the [bound for MDPs of diameter at most $D$](regret-lower-bound-for-diameter-at-most-d.md), $0.015\sqrt{(D/4)\lfloor S/2 \rfloor \lfloor (A-1)/2 \rfloor T}$, for $D \ge 12$ and one initial state. The extended abstract, P. Auer, T. Jaksch and R. Ortner, "Near-optimal Regret Bounds for Reinforcement Learning", *Advances in Neural Information Processing Systems 21* (2008), Theorem 5, states the lower bound with an unspecified constant and sketches its proof.
