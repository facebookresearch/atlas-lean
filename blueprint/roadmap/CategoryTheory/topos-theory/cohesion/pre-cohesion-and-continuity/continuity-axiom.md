# Continuity

Let $p_!\dashv p^*\dashv p_*\dashv p^!$ be a pre-cohesive adjoint string between
cartesian closed extensive categories $\mathcal E,\mathcal S$. Write
$\tau_A:p_!p^*A\xrightarrow{\cong}A$ for the counit.

The string satisfies **Continuity** if every canonical comparison

$$
\gamma_{X,A}:p_!(X^{p^*A})\longrightarrow(p_!X)^A
$$

is an isomorphism. This is the exponential comparison of $p_!$ at exponent $p^*A$,
transported along $\tau_A$; explicitly it is the transpose of evaluation using the
inverse canonical product comparison and $\tau_A^{-1}$. Thus it is a specified map,
not an arbitrary isomorphism between its source and target.

No topos or equalizer hypothesis is required by this category-level definition.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Exponential comparison](../../../monoidal-categories/cartesian-closed-functors/exponential-comparison.md)

## Proof depends on

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  Definition 2.6. [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
- M. Menni, *Continuous cohesion over sets*, TAC 29 (2014), 542–568, Definition 2.5.
  [Paper](https://tac.mta.ca/tac/volumes/29/20/29-20.pdf).
