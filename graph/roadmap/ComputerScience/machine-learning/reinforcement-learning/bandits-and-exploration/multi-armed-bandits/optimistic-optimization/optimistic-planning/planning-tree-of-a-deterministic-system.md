# Planning tree of a deterministic system

Let $X$ be a set of states, $A$ a finite set of $K \ge 1$ actions, $f \colon X \times A \to X$ a transition function,
$r \colon X \times A \to [0, 1]$ a reward function and $\gamma \in [0, 1)$ a discount factor, and fix an initial state
$x \in X$. Each sequence of actions $a = (a_0, a_1, \dots)$, finite or infinite, visits the states $x_0 = x$ and
$x_{t+1} = f(x_t, a_t)$ and collects the reward $r(x_t, a_t)$ at each time $t$.

The *planning tree* from $x$ has the finite sequences of actions as its nodes. Its root is the empty sequence
$\emptyset$; the children of a node $a$ are the $K$ sequences obtained by appending one action to $a$; the depth of a
node is its length. The value of an infinite sequence $a$ is $v(a) = \sum_{t \ge 0} \gamma^t r(x_t, a_t)$; the value
$v(a)$ of a node $a$ is the supremum of the values of the infinite sequences that begin with $a$; and
$v^* = v(\emptyset)$.

An *expanded tree* is a finite set $T$ of nodes that contains the root and, with each of its other nodes, the parent of
that node. The nodes of $T$ are called expanded, and $S(T)$ is the set of the nodes outside $T$ whose parent lies in
$T$. For $a \in S(T)$ of depth $h$, let

$$
u_T(a) = \sum_{t=0}^{h-1} \gamma^t r(x_t, a_t), \qquad b_T(a) = u_T(a) + \frac{\gamma^h}{1 - \gamma},
$$

the discounted reward collected along $a$ and that reward plus the largest discounted reward that later steps can add.
For $a \in T$, $u_T(a)$ and $b_T(a)$ are the largest values of $u_T$ and of $b_T$ over the children of $a$, which lie in
$T \cup S(T)$; this defines them from the nodes of $S(T)$ upward.

## Depends on

- [Least upper bound of a subset](../../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

None.

## Sources

- J.-F. Hren and R. Munos, *Optimistic planning of deterministic systems*, Recent Advances in Reinforcement Learning
  (EWRL 2008), Lecture Notes in Computer Science, Springer, 2008, pp. 151–164,
  [DOI 10.1007/978-3-540-89722-4_12](https://doi.org/10.1007/978-3-540-89722-4_12); author copy
  [HAL hal-00830182v1](https://hal.science/hal-00830182v1), with the page numbers of that copy: Section 2 (the system,
  p. 3), Section 3.1 (the tree, its values, the expanded nodes and the u-values, pp. 5–6) and Section 4.1 (the b-values,
  p. 8).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129; author copy
  [HAL hal-00747575v5](https://hal.science/hal-00747575v5): Sections 5.1.1 and 5.1.3 (pp. 92–94).
