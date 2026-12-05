# Strong free-orbit functors are torsor-indexed lax functors

Let $E=N(\mathrm{Free}_{C_p})\times_{N\mathrm{Fin}}\operatorname{Env}(\mathrm{Sp}^\otimes)$. For symmetric monoidal $D$, restriction to torsors gives

$$\operatorname{Fun}^{\otimes}(E,D)\simeq\operatorname{Fun}(N\mathrm{Tor}_{C_p},\operatorname{Fun}_{\mathrm{lax}}(\mathrm{Sp},D)).$$

Here $\mathrm{Tor}_{C_p}$ is the groupoid of nonempty $C_p$-torsors. The restriction is exact in a spectral variable precisely when each torsor-indexed lax functor is exact.

## Proof sketch

A finite free set is a finite family of torsors, so E is the envelope of the operad of torsor-indexed spectral objects. Apply operadic envelope universality. Strong functors preserve the disjoint-union tensor, while operations merging torsors supply exactly the lax structure in each label; torsor isomorphisms supply its functoriality.

## Depends on

- [Finite free cyclic sets and their torsor decomposition](finite-free-cyclic-sets.md)
- [The symmetric monoidal envelope of an infinity-operad](../../../../../../CategoryTheory/monoidal-categories/higher-algebra/infinity-operads/monoidal-envelopes/active-monoidal-envelope.md)
- [The category of spectra](../../../spectra.md)

## Proof depends on

- [The operadic envelope classifies algebra maps](../../../../../../CategoryTheory/monoidal-categories/higher-algebra/infinity-operads/monoidal-envelopes/active-envelope-lax-functor-universal-property.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), LemmaIII.3.7 proof, pp301–302, the displayed restriction equivalence and partial-exactness condition.
