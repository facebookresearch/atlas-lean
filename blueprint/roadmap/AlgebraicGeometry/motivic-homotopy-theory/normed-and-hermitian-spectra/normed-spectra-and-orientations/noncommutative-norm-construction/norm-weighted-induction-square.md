# The weighted norm induction square is excisive

Let p:Spec R′→Spec R be finite étale, let f:A→B be a monogenic localization in Cat_R′^fp, and let n≥0 and k≥1. Put C_n=A×B^n and C′_n=A×B×B^n. Use f_n=f×id:C_n→B^(n+1), v_n=projection:C′_n→B^(n+1) (discarding A), and w_n=f×id:C′_n→B^(n+2). The weighted square p_⊗(C_n|k f_n)→p_⊗(C_n|(k+1)f_n) over p_⊗(C′_n|k v_n)→p_⊗(C′_n|k v_n,(k+1)w_n) is cartesian in Cat_R^St and has monogenic horizontal maps and finite-presentation vertices. The vertical maps are induced by (a,b_1,…,b_n)↦(a,f(a),b_1,…,b_n). Its opposite Yoneda square is therefore degreewise excisive. As n varies these are the bars in (15.19).

## Proof sketch

Finite étale descent reduces to a split cover. Express each weighted quotient as the cube limit of intersections of the corresponding reflective subcategories. In each tensor factor, the projection v_n and the diagonal (id,f,id) give the ordinary pullback identity defining the two weighted conditions. Tensoring those pullbacks with the remaining compactly generated factors preserves limits by dualizability. Taking the finite cube limits gives the stated cartesian square. Weighted quotients of compact-generator categories are monogenic, and the finite-presentation quotient lemma applies to all vertices. The standard bar face and degeneracy maps preserve the displayed projections and diagonals; reversing the square gives (15.19).

## Depends on

- [Noncommutative excision squares](../noncommutative-excision-square.md)
- [Weighted localizations of a categorical norm](weighted-norm-localization.md)
- [Linear stable categories of finite presentation](../finite-presentation-linear-stable-category.md)

## Proof depends on

- [A weighted split norm is a cube limit](weighted-norm-cube-limit.md)
- [Finite étale descent for finite-presentation linear categories](finite-etale-linear-category-descent.md)
- [Monogenic localizations preserve finite presentation](monogenic-finite-presentation-quotient.md)
- [Compactly generated linear categories are dualizable](../../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/stable-linear-categories/compact-generated-linear-categories-dualizable.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Proposition 15.16, p. 89, square (15.19) and the displayed Cat_R^St cartesian square immediately following it; Lemmas 15.14–15.15.
