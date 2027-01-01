# Composition of approximate simulations

Let $A$, $B$ and $C$ be discrete systems with a common input set $U$ and states in a common metric space. If $R_1$ is an
input-matched $\varepsilon_1$-approximate simulation of $A$ by $B$ and $R_2$ an input-matched $\varepsilon_2$-approximate simulation of $B$
by $C$, then the relational composite $R_2 \circ R_1 = \{(x, z) : \exists y,\ (x, y) \in R_1,\ (y, z) \in R_2\}$ is an input-matched
$(\varepsilon_1 + \varepsilon_2)$-approximate simulation of $A$ by $C$.

Here $\varepsilon_1,\varepsilon_2$ are nonnegative real numbers and each system has a single-valued update map for every input. The relations need not be maximal.

## Depends on

- [Input-matched approximate simulation](input-matched-approximate-simulation.md)
- [Discrete-time dynamical system (input-driven state-update map)](../discrete-time-dynamical-system.md)
- [Binary relation as a set of ordered pairs](../../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)

## Proof depends on

- [Triangle inequality for pseudometric distance](../../../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md)

## Sources

- A. Girard and G. J. Pappas, [*Approximation Metrics for Discrete and Continuous Systems*](https://repository.upenn.edu/bitstreams/bdaf3ae5-c267-4aa1-93d6-9e911a9eb570/download), *IEEE Transactions on Automatic Control* 52(5) (2007), 782–798, Definition 10 and the proof of Proposition 2(3), p. 786. The proposition compares systems. Its proof takes maximal relations and checks the two relation clauses for their composite before treating initial states. The statement here concerns those two clauses alone.
- Mathlib, [`SetRel.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Rel.lean#L150-L152 "SetRel.comp") and [`SetRel.mem_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Rel.lean#L154 "SetRel.mem_comp"), for the witness convention: $R_2\circ R_1$ here is `SetRel.comp R₁ R₂`.
