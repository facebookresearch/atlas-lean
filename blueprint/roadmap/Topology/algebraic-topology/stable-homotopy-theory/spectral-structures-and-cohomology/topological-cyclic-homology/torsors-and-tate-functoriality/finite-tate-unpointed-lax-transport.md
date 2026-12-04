# Finite Tate is coherently lax under unpointed transport

For a finite group G, consider a groupoid-indexed family of Kan complexes each equivalent to BG, without chosen basepoints. The norm-cofiber Tate functors on their spectral diagrams transport coherently along all these equivalences, with the canonical lax symmetric monoidal refinement of fixed points to Tate. For G=C_p, restricting this transport to the central BC_p-action gives the BC_p-equivariance used by the free-set Tate functor.

## Proof sketch

The pointwise Kan norm is natural in the fiber and does not require a basepoint. The space of compatible lax Tate refinements is contractible for each fiber. The resulting categorical fibration of choices over the groupoid has contractible fibers, so its section space is contractible. This gives coherent transport; central translations are the identity-component automorphisms of BC_p.

## Depends on

- [The lax symmetric monoidal Tate functor](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/tate-lax-symmetric-monoidal.md)
- [The norm constructed from invertible diagonal ambidexterity](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/finite-fiber-norms/diagonal-kan-norm-construction.md)

## Expansion

- Construct the categorical fibration of lax Tate choices over a Kan base, its Cartesian and right-fibration reductions, the trivial Kan-fibration comparison and its contractible section space. Retain the full unpointed and central BCp transport.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), CorollaryI.3.9 proof pp233–234 (unpointed BG-fiber transport); paragraph after PropositionIII.3.6 p301 and CorollaryIII.3.8 p302.
