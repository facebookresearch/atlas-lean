# Stable units and products for a connected essential morphism

Let $p:\mathcal E\to\mathcal S$ be a connected essential geometric morphism of elementary
toposes. Write $\tau:p_!p^*\to1$ for the invertible counit. The slice left adjoint sends
$x:X\to p^*B$ to $\tau_Bp_!x:p_!X\to B$.

The following are equivalent:

1. $p$ is locally connected and $p_!$ preserves finite products;
2. $p_!$ preserves every pullback of maps $X,Y\to p^*B$;
3. every $(p/B)_!$ preserves finite products in the slices.

Condition 2 says that the reflection has stable units. Its canonical map is from
$p_!(X\times_{p^*B}Y)$ to the pullback of $\tau_Bp_!x$ and $\tau_Bp_!y$.
It does not assert preservation of arbitrary pullbacks or equalizers.

## Depends on

- [Essential geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-geometric-morphism.md)
- [Locally connected geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-and-locally-connected-geometric-morphisms.md)
- [Connected geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/connected-geometric-morphism.md)

## Proof depends on

- [Indexed adjunction](../../../fibered-categories-and-descent/indexed-categories/indexed-adjunction.md)
- [A locally connected inverse image is cartesian closed](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/locally-connected-inverse-image-is-cartesian-closed.md)

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  Proposition 10.3, using Lemmas 5.2 and 10.1–10.2.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
