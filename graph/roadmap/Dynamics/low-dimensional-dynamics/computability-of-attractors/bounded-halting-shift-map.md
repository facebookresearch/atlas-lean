# The bounded-halting shift map

Let $\mathbb N=\{0,1,2,\ldots\}$, let $X=\{0,1\}^{\mathbb N}$, and fix an effective enumeration $(M_e)_{e\in\mathbb N}$ of Turing machines, with machine descriptions computable from their indices. For $x\in X$ and $i\in\mathbb N$, define $T(x)_i$ to be $0$ if there are $j_1,j_2,\ell\in\mathbb N$ with $j_1\le i<j_2\le 2i$ and $\ell\le j_1$ such that the segment of $x$ from $j_1$ through $j_2$, including both endpoints, consists of a zero, $\ell$ ones, and a zero, and $M_\ell$ halts on empty input in at most $j_1$ steps. If no such indices exist, set $T(x)_i=x_{i+1}$. These coordinates define $T\colon X\to X$.

## Depends on

- [The Cantor space $\{0,1\}^{\mathbb{N}}$](../../topological-symbolic-dynamics/orbit-equivalence-of-cantor-minimal-systems/cantor-space.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- C. Rojas and M. Sablik, "On the algorithmic descriptive complexity of attractors in topological dynamics", Ergodic Theory and Dynamical Systems 45 (2025), 2533–2560, doi:10.1017/etds.2024.135; arXiv:2311.15234v2, Section 4.2, proof of Theorem 2, p. 13 (coordinate rule).
