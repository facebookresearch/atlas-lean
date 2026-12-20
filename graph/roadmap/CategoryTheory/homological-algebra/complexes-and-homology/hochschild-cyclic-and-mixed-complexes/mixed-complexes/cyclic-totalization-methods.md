# Mixed complexes, Connes maps, and cyclic totalizations

A homologically graded mixed complex has operators b of degree −1 and B of
degree +1 satisfying b² = B² = bB + Bb = 0. The boundary equation in degree zero
must agree with these identities when the underlying complex is connective.
Maps of mixed complexes preserve both operators.

The same mixed object gives ordinary, negative, and periodic cyclic theories.
Their relationship depends on which total uses finite sums and which uses
products. This distinction becomes essential for unbounded complexes.

## Expansion

### Mathematical dependency scaffold

1. Reuse [mixed complexes](mixed-complex.md), their maps, and
   the Connes bicomplex. Retain the original b and B formulas and the signs
   introduced by totalization.
2. Compare the ordinary cyclic total with the mixed-complex presentation of the
   SBI sequence. Identify its first-column inclusion, periodicity map, and
   connecting map on cycles.
3. Construct negative and periodic totals from their product and localization
   models. Record the topology, grading, and exact sequence of complexes.
4. Prove naturality under mixed-complex maps and compatible coefficient maps.
   Establish invariance under the exact boundedness or completion hypotheses of
   each totalization.
5. Relate completed totals to their truncation towers through homotopy limits
   and derived-limit comparisons. This step supplies the convergence theorem,
   rather than following merely from the existence of a filtration.

The completed branch uses [derived inverse-system comparisons](../../../resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/derived-inverse-systems-and-completion.md)
and [filtered convergence](../../../spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-convergence-comparisons.md).
The ordinary connective SBI comparison keeps its separate finite route.

### Ordinary cyclic homology and SBI

The connective Connes total gives maps with the homological indexing

$$
\cdots\longrightarrow HH_n(C)\xrightarrow{I}HC_n(C)
\xrightarrow{S}HC_{n-2}(C)\xrightarrow{B}HH_{n-1}(C)
\longrightarrow\cdots.
$$

Derive this sequence from the actual first-column and tail sequence of
complexes. Characterize the connecting map using a lifted cycle and its
boundary. Prove that the maps obtained from this sequence agree with the Connes
and periodicity formulas, including their signs.

The [Connes bicomplex and SBI data](../connes-bicomplexes-and-sbi-data-for-mixed-comple/README.md)
provide the relevant constructions. Their comparison and naturality belong to
the same sequence, so changing a presentation does not introduce a second
choice of connecting map.

### Negative and periodic models

Give the formal variable u degree −2. With the total differential b + uB, the
models are

$$
CC^-(C)=C[[u]],\qquad CP(C)=C[[u]][u^{-1}],\qquad
CC(C)=CP(C)/uC[[u]].
$$

Here a formal series denotes a degreewise product, with its u-adic completion;
the localization is a filtered colimit of shifts. Specify those constructions
in the ambient category, rather than treating series notation as a finite sum.
For connective inputs, compare CC(C) with the ordinary Connes total.
For unbounded inputs, distinguish this Laurent-series localization from a
totalization using products over all integer diagonals. A comparison between
them needs its own support or completion hypotheses.

Construct the maps between negative, periodic, and ordinary cyclic objects from
their short exact or distinguished sequences. Relate multiplication by u to
the shift and to S. Track the connecting maps through these comparisons.

### Completion and coefficients

An unbounded product total requires the relevant products and their homological
behavior. A comparison with a homotopy limit requires the actual inverse system
and its derived-limit terms. State the completeness, exhaustion, separation,
and vanishing conditions used by a convergence or homology comparison theorem.

Tensoring coefficients with a scalar extension need not commute with infinite
products. Construct the natural map first; prove it is invertible only under
conditions that justify this interchange. The ordinary connective comparison
and the completed comparison should retain their respective hypotheses.

### Exit criteria

- The SBI maps are identified with actual inclusion, periodicity, and boundary
  maps, with consistent indexing and connective endpoint behavior.
- Negative and periodic complexes have specified product, completion, and
  localization constructions and compatible exact sequences.
- Every model comparison commutes with b, B, I, and S where these maps occur.
- Quasi-isomorphism invariance and coefficient base change state and prove the
  hypotheses required by their chosen totalizations.
- Unbounded convergence exposes its homotopy-limit and derived-limit terms;
  examples detect a nonzero B-image and a nonidentity coefficient map.

## Depends on

- [The derived category](../../../homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Mixed complexes](mixed-complex.md)
- [Connes bicomplex and SBI data](../connes-bicomplexes-and-sbi-data-for-mixed-comple/connes-double-data.md)
- [The canonical SBI diagram functor](../canonical-sbi-morphisms-of-the-actual-connes-con/connes-sbidiagram-functor.md)

## Proof depends on

- [Exact homology sequences](../../homology-sequences-and-functoriality/long-exact-homology-sequence.md)
- [Functorial cyclic comparison](../functorial-comparison-for-cyclic-homology-of-mix/is-iso-hc-map-of-is-iso-homology-map.md)
- [Exact couples](../../../spectral-sequences/exact-couples.md)
- [Derived inverse systems for the completed branch](../../../resolutions-and-derived-functors/derived-limits-and-cohomology-of-diagrams/derived-inverse-systems-and-completion.md)
- [Convergence comparison for the completed branch](../../../spectral-sequences/spectral-sequences-of-filtered-complexes/filtered-convergence-comparisons.md)

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Cyclic Homology of Algebras](https://doi.org/10.1007/978-3-662-11389-9_2), [Variations on Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_5).
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Hochschild and Cyclic Homology”.
