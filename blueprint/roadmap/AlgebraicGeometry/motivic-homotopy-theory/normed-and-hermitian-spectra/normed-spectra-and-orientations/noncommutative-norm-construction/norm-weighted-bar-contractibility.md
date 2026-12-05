# Weighted norm bars contract in excisive presheaves

Let p:Spec R′→Spec R be finite étale and A→B a monogenic localization in Cat_R′^fp. For each integer k≥1, the simplicial representable Y_n(k)=r_(p_⊗(A×B^n|kB^(n+1))) has contractible realization in the excisive presheaf localization P_exc(SmNC_R). Here the localization to B^(n+1) is induced by A→B and the identities on the remaining factors. The statement includes the empty finite étale cover.

## Proof sketch

Work componentwise where p has constant degree d. For k>d every weighted quotient is zero, so Y_•(k)=r_0. Descend from k+1 to k using square (15.19): its lower row is Y_•(k+1)→Y_•(k), and its upper row has the two conditions kB^(n+1),(k+1)B^(n+2) on the left and kB^(n+1) on the right. Both upper bars augment to zero and have the extra degeneracy from inserting the first B-factor. The lower-left bar contracts by induction. The square is degreewise excisive: the horizontal localizations are monogenic, and after a finite étale splitting cover its cartesianness is the weighted cube-limit calculation, tensoring exact pullback squares with dualizable compactly generated factors. Excisive localization turns the square into a pushout; realization therefore makes the fourth corner contractible. For d=0 the initial k>d case applies immediately.

## Depends on

- [Weighted localizations of a categorical norm](weighted-norm-localization.md)
- [Noncommutative motivic spaces](../noncommutative-motivic-space.md)
- [Geometric realization of a simplicial object](../../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)
- [Monogenic localizations of linear stable categories](../monogenic-linear-localization.md)

## Proof depends on

- [A weighted split norm is a cube limit](weighted-norm-cube-limit.md)
- [Product decomposition of a weighted norm](weighted-norm-product-decomposition.md)
- [Finite étale descent for finite-presentation linear categories](finite-etale-linear-category-descent.md)
- [Monogenic localizations preserve finite presentation](monogenic-finite-presentation-quotient.md)
- [Compactly generated linear categories are dualizable](../../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/stable-linear-categories/compact-generated-linear-categories-dualizable.md)
- [The weighted norm induction square is excisive](norm-weighted-induction-square.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Proposition 15.16, square(15.19) and descending induction, p. 89.
