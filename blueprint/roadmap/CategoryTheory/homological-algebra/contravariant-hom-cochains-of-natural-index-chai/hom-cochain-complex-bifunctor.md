# Hom Cochain Complex Bifunctor

Let $C$ be preadditive, with object universe $u$ and morphism universe $v$, and let $G\in C$. The existing native Hom-cochain bifunctor is covariant in the coefficient object and contravariant in the nonnegative chain complex. A coefficient map $b:G\to G^{\prime}$ acts in every degree by $\varphi\mapsto b\circ\varphi$; chain maps act by precomposition.

## Sources

- [Checked native definition and complete guards](https://github.com/facebookresearch/atlas-lean/blob/fa05a3312853bb4da271e6710e5ed66a2e498928/MathlibExt/Algebra/Homology/HomCochainComplex.lean#L84), `HomologicalComplex.homCochainComplexBifunctor`.
