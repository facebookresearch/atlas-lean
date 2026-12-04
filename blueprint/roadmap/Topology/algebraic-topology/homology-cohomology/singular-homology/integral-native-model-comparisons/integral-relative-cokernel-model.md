# Relative singular chains as the concrete integral quotient

Work in a universe containing the spaces, with $\mathrm{Ab}$ and the universe lift $\mathbb Z_u$ of the integer group. Write $C_n^{\mathrm{cl}}(X)=\bigoplus_{\sigma:\Delta^n\to X}\mathbb Z$ for the classical unnormalized integral singular chains. For an embedding pair $P$, native relative chains are canonically naturally chain-isomorphic to $C_*^{\mathrm{cl}}(P.\mathrm{fst})/\operatorname{im}C_*^{\mathrm{cl}}(P.\mathrm{map})$. For a subtype pair this is $C_*^{\mathrm{cl}}(X)/C_*^{\mathrm{cl}}(A)$. Quotient boundaries and pair maps are $[c]\mapsto[\partial c]$ and $[c]\mapsto[f_\#c]$.

## Proof sketch

Transport the inclusion through the chain and image comparisons. The degreewise quotient has a descended differential because the image is a subcomplex. It is a categorical cokernel in complexes: a map killing the inclusion factors uniquely in every degree, and quotient surjectivity makes the factors commute with differentials. The degreewise-colimit witness gives the same construction. Cokernel uniqueness compares it to the native relative functor, the third object of the functorial cokernel sequence. Native quotient naturality then identifies pair maps with the concrete quotient-class maps.

## Depends on

- [The integral boundary in the simplex-sum model](integral-boundary-model.md)
- [Continuous maps in the integral simplex-sum model](integral-space-map-model.md)
- [The chain image of an arbitrary embedding pair](embedding-pair-image-model.md)
- [The native relative singular chain functor](../../../../not-yet-classified/relative-homology/native-relative-functors/relative-chain-functor.md)
- [The native quotient from absolute to relative chains](../../../../not-yet-classified/relative-homology/native-relative-functors/absolute-to-relative-chain-map.md)
- [The chosen categorical cokernel](../../../../../CategoryTheory/limits-and-colimits/shapes-of-limits/kernels-and-cokernels/native-cokernel-models/cokernel-object.md)

## Proof depends on

- [The abelian-group cokernel as a quotient](../../../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/limits-and-colimits-of-groups-and-abelian-groups/concrete-cokernels/cokernel-as-group-quotient.md)
- [A colimit of complexes from its degreewise cocones](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/limits-and-colimits-of-complexes/native-degreewise-colimits/colimit-from-degreewise-evaluations.md)
- [The cokernel functor on arrows](../../../../../CategoryTheory/limits-and-colimits/shapes-of-limits/kernels-and-cokernels/native-cokernel-models/cokernel-functor-on-arrows.md)
- [Cokernel Sequence Functor](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/functorial-cokernel-sequences/cokernel-sequence-functor.md)
- [Naturality of the relative chain quotient](../../../../not-yet-classified/relative-homology/native-relative-functors/relative-chain-quotient-naturality.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 2.1, induced maps and Proposition 2.9 pp.110–111; relative quotient construction p.115 and induced pair maps p.118.
- [Native source and compiled-signature inventory](../../../../../../sources/singular-homology-integral-native-dictionary.json).
