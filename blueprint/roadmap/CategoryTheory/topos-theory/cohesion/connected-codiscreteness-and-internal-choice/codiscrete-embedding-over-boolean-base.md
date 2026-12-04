# The codiscrete embedding over a Boolean base

Let $p:\mathcal E\to\mathcal S$ be a local essential geometric morphism of elementary
toposes, and suppose $\mathcal S$ is Boolean. Then the following are equivalent:

1. $p$ is hyperconnected;
2. the Nullstellensatz holds;
3. the subtopos inclusion $p^!:\mathcal S\to\mathcal E$ is dense, meaning $p^!0\cong0$;
4. this inclusion is the double-negation sheaf subtopos $\mathcal E_{\neg\neg}\to\mathcal E$,
   up to equivalence over $\mathcal E$.

Here the inverse image of the inclusion is $p_*$, with $p_*\dashv p^!$. Boolean means that
every subobject has a complement. The double-negation topology is the Lawvere–Tierney
endomorphism $\neg\neg:\Omega\to\Omega$.

In particular the conclusion of part 4 holds for every pre-cohesive $p$ with Boolean
base. No finite-product preservation by $p_!$ is assumed for the four-condition equivalence.

## Depends on

- [Local geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)
- [Essential and locally connected geometric morphisms](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-and-locally-connected-geometric-morphisms.md)
- [Hyperconnected geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/hyperconnected-geometric-morphism.md)
- [Equivalent Nullstellensatz conditions](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/nullstellensatz-conditions.md)
- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)

## Proof depends on

- [Hyperconnectedness of a local morphism is equivalent to a monic canonical map](../punctual-local-connectedness/local-hyperconnected-iff-canonical-map-monic.md)

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Lemmas 4.1–4.3, Proposition 4.4 and Corollary 4.5.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §§V.1–V.2
  and VI.1, for Lawvere–Tierney topologies, sheaves and Boolean toposes.
