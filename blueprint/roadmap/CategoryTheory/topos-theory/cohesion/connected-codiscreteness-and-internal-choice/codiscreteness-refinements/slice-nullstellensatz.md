# Epicity of the pieces unit is preserved by discrete slicing

Let $p:\mathcal E\to\mathcal S$ be a connected essential geometric morphism of elementary
toposes, and let $\sigma:1_{\mathcal E}\to p^*p_!$ be the unit of $p_!\dashv p^*$.
If every $\sigma_X$ is epic, then for every $B\in\mathcal S$ every component of the unit
of

$$
(p/B)_!\dashv(p/B)^*:\mathcal E/p^*B\rightleftarrows\mathcal S/B
$$

is epic. For $x:X\to p^*B$, the underlying map of this slice unit is $\sigma_X$; its
codomain's map to $p^*B$ is

$$
p^*p_!X\xrightarrow{p^*p_!x}p^*p_!p^*B
\xrightarrow{p^*\varepsilon_B}p^*B,
$$

where $\varepsilon:p_!p^*\to1_{\mathcal S}$ is the counit.
This is the unit formulation used for the slice Nullstellensatz. No localness, product
preservation or Continuity assumption is imposed on this lemma.

## Depends on

- [Connected geometric morphism](../../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/connected-geometric-morphism.md)
- [Essential geometric morphism](../../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-geometric-morphism.md)
- [Adjunction](../../../../adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

- [Slice adjunction induced by a left adjoint](../../../../constructions-of-categories/slice-adjunction-of-a-left-adjoint.md)

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, TAC 30 (2015), 909–932,
  Lemma 5.6 and its displayed unit diagram, pp. 918–919.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
