# Total right derivation on K-injective models

For a module complex $X$ use a quasi-isomorphism $i:X\to I$ into a K-injective complex.
The [Grothendieck existence theorem](../../../../Algebra/not-yet-classified/functorial-resolution/exists-quasi-iso-is-kinjective-of-is-gro.md) supplies this direction of replacement.
Let $F:\mathcal A\to\mathcal B$ be additive between module categories, $F^\bullet$ its
termwise action and $Q$ with a subscript localization at quasi-isomorphisms of integer
cochain complexes. For $\mathbf R F:D(\mathcal A)\to D(\mathcal B)$ seek a universal unit

$$
\eta_F:Q_{\mathcal B} F^\bullet\longrightarrow (\mathbf R F) Q_{\mathcal A}.
$$

## Expansion

1. Use homotopy classes between K-injective models to define the action on morphisms.
   Verify functoriality, preservation of homotopies by $F^\bullet$ and independence of
   the model. Test K-injectivity on maps from arbitrary acyclic complexes. To see why
   termwise injectivity alone is insufficient, seek an acyclic complex of injectives
   without a contracting homotopy and test its identity map.
2. Prove the left Kan extension property of the unit and invertibility of its component
   at $I$. Compare $(\mathbf R F)(Q_{\mathcal A}X)$ with $Q_{\mathcal B}(F^\bullet I)$ by
   applying $(\mathbf R F)(Q_{\mathcal A}i)$ and then the inverse of $\eta_F(I)$.
3. For an object $M$ in degree zero and $n\geq 0$, compare $H^n((\mathbf R F)(M[0]))$
   naturally with $R^n F(M)$ via a nonnegative injective resolution. Include the map
   out of $F(M)$ in degree zero. Distinguish the
   [finite cohomological dimension comparison](../../resolutions-and-derived-functors/right-derived-functors/functorial-injective-single/right-derived-single-iso-of-resolution.md)
   using functorial termwise injective models from the K-injective argument.
4. For other abelian categories require chosen derived categories and K-injective
   replacements for all inputs; for the degreewise comparison also require ordinary
   injective resolutions. Separate the [functorial Grothendieck construction](../../../../Algebra/not-yet-classified/functorial-resolution/exists-functorial-quasi-iso-is-kinjectiv.md)
   from the conditional argument.

## Depends on

- [Additive functors](../../../additive-and-abelian-categories/additive-and-linear-functors/additive-functors/statement.md)
- [Cochain complexes](../../complexes-and-homology/cochain-complex.md)
- [Quasi-isomorphisms](../../complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)
- [The derived category](derived-category.md)
- [The K-injective condition](../homotopy-category-of-complexes/homotopically-injective-complexes/the-k-injective-condition.md)
- [Right derivation along a localization](../../resolutions-and-derived-functors/total-derived-functors/right-derivation-along-a-localization/statement.md)
- [Degreewise right derivation](../../resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md)

## Proof depends on

- [K-injective replacements in Grothendieck abelian categories](../../../../Algebra/not-yet-classified/functorial-resolution/exists-quasi-iso-is-kinjective-of-is-gro.md)
- [Maps into a K-injective complex](maps-to-k-injectives.md)
- [Homotopy equivalences between injective models](quasi-isomorphisms-of-k-injectives.md)
- [Bounded-below complexes of injectives](bounded-below-injectives.md)
- [Injective resolutions](../../resolutions-and-derived-functors/projective-and-injective-resolutions/injective-resolutions-as-augmented-complexes/statement.md)
- [Homotopy equivalence](../homotopy-category-of-complexes/chain-homotopy-equivalence.md)

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [the Grothendieck instance for modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/AB.lean#L52) and [`CategoryTheory.Functor.IsRightDerivedFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Derived/RightDerived.lean#L53).
- Further reading: The Stacks Project, *Derived Categories*, K-injective complexes, [Tag 070G](https://stacks.math.columbia.edu/tag/070G), revision `a04446e57ec1fbc252a871afcec7752fb2807b14` (not read; unverified).
- Further reading: Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [The Derived Category](https://doi.org/10.1017/CBO9781139644136) (not read; unverified).
