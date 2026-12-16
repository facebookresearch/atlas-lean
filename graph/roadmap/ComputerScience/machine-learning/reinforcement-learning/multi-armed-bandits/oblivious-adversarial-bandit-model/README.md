# Oblivious adversarial bandit model

The objects of a $k$-armed oblivious adversarial bandit on which its regret is defined: the policies, the history of
play on a reward table and the action law of a policy on a reward table.

- [Policy for an oblivious adversarial bandit](policy.md)
- [History of play on a reward table](history.md)
- [Action law of a policy on a reward table](action-law.md)

## Bandit convex optimization with two-point feedback

In bandit convex optimization the learner plays, in each round, a point of a convex set $\mathcal K \subseteq \mathbb R^d$,
an adversary chooses a convex loss function, and the learner sees only values of the loss at points it queries, never
its gradient. When the learner may query two values per round, the difference of the loss at two opposite random points
around its current point estimates the gradient of an averaged loss, and online gradient descent on these estimates has
regret of order $d \sqrt n$ over $n$ rounds (Bubeck and Cesa-Bianchi, 2012, Section 6.1).

- [Online gradient descent with two-point bandit feedback](online-gradient-descent-with-two-point-feedback.md)
- [Gradient of a ball average as a sphere average](gradient-of-a-ball-average-as-a-sphere-average.md)
- [Regret of online gradient descent with two-point bandit feedback](regret-of-online-gradient-descent-with-two-point-feedback.md)
