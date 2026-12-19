# Input-matched approximate simulation

Let $A=(X_A,U,f_A)$ and $B=(X_B,U,f_B)$ be discrete-time systems with state sets in a common metric space $(X,d)$. Each input $u\in U$ gives a unique next state in each system. Let $\varepsilon\ge 0$ be real.

An **input-matched $\varepsilon$-approximate simulation of $A$ by $B$** is a relation $R\subseteq X_A\times X_B$ such that each $(x,y)\in R$ satisfies

$$
d(x,y)\le\varepsilon,\qquad
(f_A(x,u),f_B(y,u))\in R\quad\text{for every }u\in U.
$$

The input is the same on both sides. This is a condition on a relation, not a requirement that the relation cover the initial states.

## Depends on

- [Discrete-time dynamical system (input-driven state-update map)](../discrete-time-dynamical-system.md)
- [Binary relation as a set of ordered pairs](../../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Separation by a finite real distance](../../../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)

## Sources

- A. Girard and G. J. Pappas, [*Approximation Metrics for Discrete and Continuous Systems*](https://repository.upenn.edu/bitstreams/bdaf3ae5-c267-4aa1-93d6-9e911a9eb570/download), *IEEE Transactions on Automatic Control* 52(5) (2007), 782–798, Definitions 1 and 6, pp. 783–784, and Definitions 10–11, p. 786. In Definition 10 take inputs as labels, states as observations in $X$, and the update maps as the unique labelled successors. For an empty input set the successor clause is vacuous.
- Mathlib, [`MetricSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Defs.lean#L70-L71 "MetricSpace"), for the common distance structure.
