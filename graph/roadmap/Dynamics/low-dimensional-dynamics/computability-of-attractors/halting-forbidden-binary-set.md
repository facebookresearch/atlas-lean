# The binary set defined by halting-forbidden words

Take $\mathbb N=\{0,1,2,\ldots\}$ and fix an effective enumeration $(M_e)_{e\in\mathbb N}$ of Turing machines, so that a machine description can be computed from its index. Write $01^n0$ for a zero, then $n$ ones, then a zero; for $n=0$ this is $00$. The halting-forbidden set $A\subseteq\{0,1\}^{\mathbb N}$ consists of the sequences in which no contiguous word $01^n0$ occurs at any position for any $n$ such that $M_n$ halts on empty input.

## Depends on

- [The Cantor space $\{0,1\}^{\mathbb{N}}$](../../topological-symbolic-dynamics/orbit-equivalence-of-cantor-minimal-systems/cantor-space.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- C. Rojas and M. Sablik, "On the algorithmic descriptive complexity of attractors in topological dynamics", Ergodic Theory and Dynamical Systems 45 (2025), 2533–2560, doi:10.1017/etds.2024.135; arXiv:2311.15234v2, Section 4.2, proof of Theorem 2, p. 13 (definition of the system).
