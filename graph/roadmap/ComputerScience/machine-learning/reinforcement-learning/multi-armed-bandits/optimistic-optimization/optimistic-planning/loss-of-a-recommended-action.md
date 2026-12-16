# Loss of a recommended action

In the [planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md) from a state $x$, with
action set $A$, the *loss* of recommending an action $a \in A$ is $v^* - v(a)$, where $v(a)$ is the value of the node of
depth one made of the action $a$. A planning algorithm that recommends the action $a(n)$ after $n$ rounds has the loss
$r_n = v^* - v(a(n))$.

## Remarks

The sources define the loss with the optimal action-value function $Q^*$ of the system, as
$\max_{a' \in A} Q^*(x, a') - Q^*(x, a(n))$: what is lost by taking $a(n)$ and acting optimally afterwards rather than
acting optimally from the start (Hren and Munos, equation (1), p. 4; Munos, equation (5.1), p. 93). Hren and Munos then
evaluate it in the planning tree as the difference of the values of the root and of the recommended node (proofs of
Theorems 1 and 2, p. 7 and p. 9).

## Depends on

- [Planning tree of a deterministic system](planning-tree-of-a-deterministic-system.md)

## Proof depends on

None. This page is a definition.

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy: Section 2, equation (1)
  (p. 4), and the proofs of Theorems 1 and 2 (p. 7 and p. 9).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129; author copy
  [HAL hal-00747575v5](https://hal.science/hal-00747575v5): Section 5.1.2, equation (5.1) (p. 93).
