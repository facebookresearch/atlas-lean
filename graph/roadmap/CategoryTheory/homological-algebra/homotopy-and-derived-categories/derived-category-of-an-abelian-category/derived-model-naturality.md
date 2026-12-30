# Uniqueness and natural transformations on resolution models

Let $F,G:\mathcal A\to\mathcal B$ be additive functors between abelian categories with
chosen derived categories, and $t:F\Rightarrow G$ a natural transformation. Compare the
transformation induced by the universal property with termwise $t^\bullet$ evaluated
on a common replacement. Treat the two variances of the universal comparison separately.

## Expansion

1. Write $Q_{\mathcal A},Q_{\mathcal B}$ for the localization functors. Given total
   left derivations with counits $\epsilon_F,\epsilon_G$, characterize $\mathbf L t$ by

    $$
    \epsilon_G\circ ((\mathbf L t)Q_{\mathcal A})=(Q_{\mathcal B} t^\bullet)\circ\epsilon_F.
    $$

    When K-projective replacements exist, check that the component at $X$ corresponds
    to $Q_{\mathcal B}(t^\bullet_P)$ for each such replacement $P\to X$.
2. For total right derivations with units $\eta_F,\eta_G$, characterize $\mathbf R t$ by

    $$
    ((\mathbf R t)Q_{\mathcal A})\circ\eta_F=\eta_G\circ(Q_{\mathcal B} t^\bullet).
    $$

    When K-injective replacements exist, compare with $Q_{\mathcal B}(t^\bullet_I)$
    on each model $X\to I$.
3. On each side check identities and vertical composition. Apply the identity of $F$
   to two choices of its derivation: identify the unique isomorphism compatible with
   their counits or units and verify compatibility with change of model and with
   the degreewise comparisons. Uniqueness here concerns the localized functors,
   not a unique cochain map between the chosen resolutions.

## Depends on

- [Additive functors](../../../additive-and-abelian-categories/additive-and-linear-functors/additive-functors/statement.md)
- [Natural transformations](../../../categories-and-functors/natural-transformation.md)
- [The derived category](derived-category.md)
- [Left derivation along a localization](../../resolutions-and-derived-functors/total-derived-functors/left-derivation-along-a-localization/statement.md)
- [Right derivation along a localization](../../resolutions-and-derived-functors/total-derived-functors/right-derivation-along-a-localization/statement.md)
- [Computation on K-projective models](total-left-on-k-projectives.md)
- [Computation on K-injective models](total-right-on-k-injectives.md)

## Proof depends on

- [Maps out of a K-projective complex](maps-from-k-projectives.md)
- [Maps into a K-injective complex](maps-to-k-injectives.md)
- [The homotopy category](../homotopy-category-of-complexes/the-homotopy-category-of-complexes/quotienting-maps-by-homotopy.md)

## Sources

- For the universal comparisons, the mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `CategoryTheory.Functor`:
  [left transformations, their laws and uniqueness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Derived/LeftDerived.lean#L89-L135) and
  [right transformations, their laws and uniqueness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Derived/RightDerived.lean#L92-L138).
- Further reading: Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [The Derived Category](https://doi.org/10.1017/CBO9781139644136) (not read; unverified).
