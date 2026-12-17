# The bounded-halting shift map is computable

For any effective enumeration $(M_e)_{e\in\mathbb N}$ of Turing machines as in the definition of the bounded-halting shift map $T$, the map $T$ is computable. That is, a single algorithm, given $n\in\mathbb N$ and an oracle that returns $x_i$ on query $i\in\mathbb N$ for a binary sequence $x$, returns the length-$n$ prefix of $T(x)$, starting at coordinate $0$ and empty when $n=0$.

## Depends on

- [The bounded-halting shift map](bounded-halting-shift-map.md)
- [The Cantor space $\{0,1\}^{\mathbb{N}}$](../../topological-symbolic-dynamics/orbit-equivalence-of-cantor-minimal-systems/cantor-space.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- C. Rojas and M. Sablik, "On the algorithmic descriptive complexity of attractors in topological dynamics", Ergodic Theory and Dynamical Systems 45 (2025), 2533–2560, doi:10.1017/etds.2024.135; arXiv:2311.15234v2, Section 4.1, p. 12 (finite-prefix computability criterion), and Section 4.2, proof of Theorem 2, p. 13 (coordinate rule).
