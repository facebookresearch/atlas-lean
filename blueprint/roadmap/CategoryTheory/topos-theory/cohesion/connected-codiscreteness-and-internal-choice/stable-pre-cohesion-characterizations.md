# Stable pre-cohesion and pullbacks over discrete bases

Let $p:\mathcal E\to\mathcal S$ be a connected essential geometric morphism of elementary
toposes. Write $\tau:p_!p^*\to1$ for the invertible counit. The slice left adjoint sends
$x:X\to p^*B$ to $\tau_B\circ p_!x:p_!X\to B$.

The following conditions are equivalent:

1. $p$ is locally connected and $p_!$ preserves finite products;
2. $p_!$ preserves every pullback $X\times_{p^*B}Y$, for maps $X,Y\to p^*B$;
3. for every $B\in\mathcal S$, $(p/B)_!$ preserves finite products in the slices.

Condition 2 says that the reflection $p_!\dashv p^*$ has **stable units**. More explicitly,
the map from $p_!(X\times_{p^*B}Y)$ to the pullback of
$\tau_B\circ p_!x$ and $\tau_B\circ p_!y$ is an isomorphism.

If $p$ is pre-cohesive, the three conditions are also equivalent to stable pre-cohesion.
Thus a pre-cohesive $p$ is stably pre-cohesive if and only if it is locally connected.
This does not assert preservation of all pullbacks or equalizers by $p_!$.

## Depends on

- [Essential and locally connected geometric morphisms](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-and-locally-connected-geometric-morphisms.md)
- [Connected geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/connected-geometric-morphism.md)
- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Stably pre-cohesive geometric morphisms](stably-pre-cohesive.md)

## Proof depends on

- [Codiscrete fiberings](codiscrete-fibering.md)
- [Frobenius reciprocity and exponential-ideal criteria](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/frobenius-and-exponential-ideal-criteria.md)

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Lemmas 5.2, 5.5–5.6 and 10.1–10.2, Proposition 10.3 and Corollary 10.4.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
