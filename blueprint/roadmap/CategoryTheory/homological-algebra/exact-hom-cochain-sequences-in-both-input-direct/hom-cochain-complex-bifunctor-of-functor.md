# Hom Cochain Complex Bifunctor Of Functor

Let $C$ be preadditive, with object universe $u$ and morphism universe $v$, and let $G\in C$. For any category $X$ and a functor $K:X\to\mathrm{Chain}(C,\mathbb N)$, the existing family Hom construction gives $C\to X^{op}\to\mathrm{Cochain}(\mathrm{Ab}_v,\mathbb N)$ by composing the Hom bifunctor with $K^{op}$. The index-category universes may differ from the coefficient-category universes.

## Sources

- [Checked native definition and complete guards](https://github.com/facebookresearch/atlas-lean/blob/fa05a3312853bb4da271e6710e5ed66a2e498928/MathlibExt/Algebra/Homology/HomCochainComplexShortExact.lean#L180), `HomologicalComplex.homCochainComplexBifunctorOfFunctor`.
