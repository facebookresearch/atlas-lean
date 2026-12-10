# The interval domain has infinite strictly increasing chains

The [integer interval domain](../numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md) $\mathcal{I}(\mathbb{Z})$ has infinite strictly increasing chains, such as $[0, 1] \sqsubset [0, 2] \sqsubset \cdots \sqsubset [0, n] \sqsubset \cdots$; hence a widening is required to enforce convergence. For the loop `X ← 0; while X < 40 do X ← X + 1 done`, widening at the loop head with the standard interval widening $\nabla$ gives $[0, 0] \mathbin{\nabla} ([0, 0] \sqcup [1, 1]) = [0, 0] \mathbin{\nabla} [0, 1] = [0, +\infty]$.

## Depends on

- [Interval abstract domain and Galois insertion](../numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md)
- [Soundness of interval arithmetic and comparison guards](../numerical-abstract-domains/soundness-of-interval-arithmetic-and-guards.md)
- [Widening and narrowing operators on a partial order](../../static-analysis/widening-and-narrowing/operators.md)

## Proof depends on

- [Interval abstract domain and Galois insertion](../numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md)
- [Soundness of interval arithmetic and comparison guards](../numerical-abstract-domains/soundness-of-interval-arithmetic-and-guards.md)
- [Guarded widening iteration reaches a sound bound](../../static-analysis/widening-and-narrowing/upward.md)
- [Kleene's supremum for dcpos is the least fixed point of the ω-chain construction](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/i-sup-iterate-bot-eq-lfp.md)

## Sources

- P. Cousot and R. Cousot, "Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints", *Proceedings of the 4th ACM POPL*, 1977, pp. 238–252, Sections 4.1 and 7, <https://doi.org/10.1145/512950.512973>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.5.2 (Standard widening) and Example 4.3, <https://doi.org/10.1561/2500000034>
