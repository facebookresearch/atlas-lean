# Assume–guarantee contracts over behaviours

Fix a set $B$ of behaviours. A component is modelled by the subset of $B$ it can exhibit, and a property by the subset it permits. Neither subset has to be nonempty.

An *assume–guarantee contract* over $B$ is an ordered pair $C=(A,G)$ of properties. The assumption $A$ specifies what the component expects of its environment. The guarantee $G$ specifies what the component must deliver when that assumption is met. Both properties refer to the same space $B$.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. X. Incer Romeo, [*The Algebra of Contracts*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2022/EECS-2022-99.html), PhD dissertation, UC Berkeley, 2022, UCB/EECS-2022-99, Definitions 2.3.1–2.3.2 (pp. 16–17), §2.4 (p. 18) and Definition 6.2.1 (p. 71).
