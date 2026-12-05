# The resolvent equation maps an operator core densely onto the space

Let E be a real or complex Banach space, A a closed linear operator, D a graph-norm core of A, and λ a scalar resolvent parameter (λI-A:D(A)→E is bijective with bounded inverse). Then (λI-A)D is norm-dense in E.

## Proof sketch

The map λI-A is bounded from the graph-norm domain to E, since ||λx-Ax||≤max(|λ|,1)(||x||+||Ax||). Approximate any domain vector in graph norm by vectors in D. Their images converge, and surjectivity fills E.

## Depends on

- [Cores for closed Banach-space operators](../../operator-core.md)
- [Bounded linear operators between normed spaces](../../../bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version 19 March 2026, based on winter 2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem3.14, core-image argument, printed p.83.
