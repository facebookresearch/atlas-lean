# Policies that recommend near-optimal actions are near-optimal

Let $X$ be a set, $A$ a finite nonempty set, $f \colon X \times A \to X$, $r \colon X \times A \to [0, 1]$ and
$\gamma \in [0, 1)$. For a policy $\pi \colon X \to A$ and a state $y$, let
$V^\pi(y) = \sum_{t \ge 0} \gamma^t r(y_t, \pi(y_t))$, where $y_0 = y$ and $y_{t+1} = f(y_t, \pi(y_t))$; let
$V^*(y) = \sup_\pi V^\pi(y)$, the supremum over all policies, and $Q^*(y, a) = r(y, a) + \gamma V^*(f(y, a))$ for
$a \in A$. If $\varepsilon \ge 0$ and a policy $\pi$ satisfies $Q^*(y, \pi(y)) \ge V^*(y) - \varepsilon$ at every state
$y$, then

$$
V^*(y) - V^\pi(y) \le \frac{\varepsilon}{1 - \gamma} \quad \text{for every state } y.
$$

## Depends on

- [Least upper bound of a subset](../../../../../../Order/ordered-sets/supremum.md)

## Proof depends on

- [Least upper bound of a subset](../../../../../../Order/ordered-sets/supremum.md)

The proof uses only the hypothesis, the identity $V^\pi(y) = r(y, \pi(y)) + \gamma V^\pi(f(y, \pi(y)))$ that follows
from the definition of $V^\pi$, and the bounds $0 \le V^\pi \le V^* \le 1/(1-\gamma)$, through the supremum over the
states of $V^* - V^\pi$.

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy: Section 2, Proposition 1
  and its proof (p. 4), where $Q^*(y, a)$ is the supremum over policies $\pi$ of $r(y, a) + \gamma V^\pi(f(y, a))$.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129; author copy
  [HAL hal-00747575v5](https://hal.science/hal-00747575v5): Section 5.1.2 (p. 93), which states it with a reference to
  Hren and Munos.
