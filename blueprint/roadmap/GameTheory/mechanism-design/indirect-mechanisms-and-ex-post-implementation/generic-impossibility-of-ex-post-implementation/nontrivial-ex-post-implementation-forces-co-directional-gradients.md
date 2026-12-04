# Nontrivial ex post implementation forces co-directional gradients

In a [two-agent two-alternative environment](two-agent-two-alternative-environments-with-multidimensional-signals.md) with responsive [relative valuations](relative-valuations-and-indifference-sets.md), let $(\psi, t)$ be a nontrivial ex post incentive compatible mechanism.

1. If the relative transfers $\tau^i$ are continuous on $\operatorname{int} S^{-i}$ for both $i$, then there are $\hat s \in I$ and $y \in \mathbb{R}^{d^i}$ such that $\nabla_{s^i}\mu^i(s)$ and $\nabla_{s^i}\mu^{-i}(s) - y$ are co-directional for every $s \in I^i(\hat s)$.
2. If the relative transfer $\tau^{-i}$ is discontinuous at some $\hat s^i \in \operatorname{int} S^i$, then there are $y \in \mathbb{R}^{d^i}$ and a nonempty open set $Q \subseteq S^{-i}$ such that $\nabla_{s^i}\mu^i(\hat s^i, q)$ and $y$ are co-directional for every $q \in Q$.

## Proof sketch

If the gradients of two functions vanishing at a point are not co-directional there, a small move makes one negative and the other positive. On the common indifference set this would give a nearby state at which the two agents strictly prefer different alternatives at their prices, against the taxation principle; when $\tau^{-i}$ is differentiable this is the first part with $y = \nabla_{s^i}\tau^{-i}(\hat s^i)$, and otherwise the vector $y$ is built from directional derivatives of $\tau^{-i}$ along the indifference set. A jump of $\tau^{-i}$ at $\hat s^i$ makes agent $i$ indifferent on an open set of the other agent's signals, where the same perturbation argument forces his gradients to share a direction.

## Depends on

- [Two-agent two-alternative environments with multidimensional signals](two-agent-two-alternative-environments-with-multidimensional-signals.md)
- [Relative valuations and indifference sets](relative-valuations-and-indifference-sets.md)

## Proof depends on

- [The ex post taxation principle](the-ex-post-taxation-principle.md)
- [Agents share the indifference set of an ex post implementable choice function](agents-share-the-indifference-set-of-an-ex-post-implementable-choice-function.md)

## Sources

- Philippe Jehiel, Moritz Meyer-ter-Vehn, Benny Moldovanu and William R. Zame, "The Limits of ex post Implementation", Econometrica 74(3) (2006), 585–610, doi:10.1111/j.1468-0262.2006.00675.x, Section 3, condition (4) and Proposition 3.3 (p. 591); proof in Section 7.1, Lemma 7.1 and the proof of Proposition 3.3 (pp. 600–603).
