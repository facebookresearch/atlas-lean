# Epi-continuity

Let $p_!\dashv p^*\dashv p_*\dashv p^!$ be a pre-cohesive adjoint string between
cartesian closed extensive categories $\mathcal E,\mathcal S$. It satisfies
**epi-continuity** if every canonical comparison

$$
\gamma_{X,A}:p_!(X^{p^*A})\longrightarrow(p_!X)^A
$$

is epic, for $X\in\mathcal E$ and $A\in\mathcal S$. The comparison is the exponential
comparison of $p_!$ at exponent $p^*A$, transported along the invertible counit
$p_!p^*A\cong A$. Epicity is componentwise in $\mathcal S$; no topos, equalizer or
Continuity assumption is part of this predicate.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Exponential comparison](../../../monoidal-categories/cartesian-closed-functors/exponential-comparison.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  Definition 2.8. [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
