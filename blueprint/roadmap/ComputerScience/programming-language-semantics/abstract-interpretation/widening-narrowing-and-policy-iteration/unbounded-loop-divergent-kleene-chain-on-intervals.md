# Unbounded loop produces a strictly ascending infinite Kleene chain on intervals

Removing the widening termination operator on the infinite-height integer interval lattice causes plain Kleene iteration for the unbounded increment loop to produce an infinite strictly ascending chain that never stabilizes in finite time.

Consider the non-deterministic increment loop `x := 0; while (*) { x := x + 1 }` over integer state $x \in \mathbb{Z}$, abstracted in the [integer interval domain](../numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md) $\mathcal{I}(\mathbb{Z})$ by the monotone loop-head transformer

$$
F^\sharp(I) = [0, 0] \sqcup \bigl(I +^\sharp [1, 1]\bigr),
$$

using [sound interval addition](../numerical-abstract-domains/soundness-of-interval-arithmetic-and-guards.md) with $\bot +^\sharp [1, 1] = \bot$.

1. **Failure of finite termination without widening (hypothesis-removal check).** Iterating the pure Kleene recurrence $K_0 = \bot$, $K_{n+1} = F^\sharp(K_n)$ (dropping the widening operator $\nabla$) yields, by induction on $n \in \mathbb{N}$,

$$
K_0 = \bot, \qquad K_{n+1} = [0, n] \quad \text{for every } n \in \mathbb{N}.
$$

This forms a strictly ascending infinite chain $\bot \sqsubset [0, 0] \sqsubset [0, 1] \sqsubset [0, 2] \sqsubset \cdots$ in $\mathcal{I}(\mathbb{Z})$: for every $n \in \mathbb{N}$, $K_{n+1} \neq K_n$, so plain Kleene iteration never reaches the least fixed point $\operatorname{lfp}(F^\sharp) = \bigsqcup_{n \in \mathbb{N}} K_n = [0, +\infty]$ (whose concretization is $\mathbb{Z}_{\ge 0}$) in finitely many steps, demonstrating that finite-time convergence on infinite-height lattices requires an extrapolation mechanism such as widening (or a non-Kleene fixed-point solver such as policy iteration).
2. **Finite stabilization with widening restored.** Under guarded iteration with standard interval widening $\nabla$, $W_0 = [0, 0]$, $F^\sharp(W_0) = [0, 1]$, $W_1 = W_0 \mathbin{\nabla} F^\sharp(W_0) = [0, +\infty]$, and $F^\sharp(W_1) = [0, +\infty] \sqsubseteq W_1$, stabilizing at the exact least fixed point $[0, +\infty]$ in $2$ iterations.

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
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.2.5, <https://doi.org/10.1561/2500000034>
