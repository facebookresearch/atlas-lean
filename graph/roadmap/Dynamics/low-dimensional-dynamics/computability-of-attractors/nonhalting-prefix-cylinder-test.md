# A prefix cylinder tests nonhalting

Let $A$ be the halting-forbidden set for the effective enumeration $(M_e)_{e\in\mathbb N}$. For $n\in\mathbb N$, let $[01^n0]_0$ be the set of binary sequences whose first $n+2$ symbols form the word $01^n0$. Then $[01^n0]_0\cap A\ne\varnothing$ if and only if $M_n$ does not halt on empty input.

## Depends on

- [The binary set defined by halting-forbidden words](halting-forbidden-binary-set.md)
- [The Cantor space $\{0,1\}^{\mathbb{N}}$](../../topological-symbolic-dynamics/orbit-equivalence-of-cantor-minimal-systems/cantor-space.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- C. Rojas and M. Sablik, "On the algorithmic descriptive complexity of attractors in topological dynamics", Ergodic Theory and Dynamical Systems 45 (2025), 2533–2560, doi:10.1017/etds.2024.135; arXiv:2311.15234v2, Section 4.2, proof of Theorem 2, p. 14 (prefix-cylinder equivalence before Claim 1).
