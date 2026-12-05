# Mono-continuity

Let $p_!\dashv p^*\dashv p_*\dashv p^!$ be a pre-cohesive adjoint string between
cartesian closed extensive categories $\mathcal E,\mathcal S$. It satisfies
**mono-continuity** if every canonical comparison

$$
\gamma_{X,A}:p_!(X^{p^*A})\longrightarrow(p_!X)^A
$$

is monic, for $X\in\mathcal E$ and $A\in\mathcal S$. The comparison is the exponential
comparison of $p_!$ at exponent $p^*A$, transported along the invertible counit
$p_!p^*A\cong A$. Monicity is componentwise in $\mathcal S$, not a requirement that
some map with the same endpoints be monic. No equalizers, topos structure or
Continuity assumption is included in the definition.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Exponential comparison](../../../monoidal-categories/cartesian-closed-functors/exponential-comparison.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  paragraph following Proposition 3.4, specifying the monic-comparison condition.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
