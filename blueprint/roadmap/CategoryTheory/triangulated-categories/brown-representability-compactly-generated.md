# Brown representability in compactly generated triangulated categories

Let $\mathcal T$ be a locally small triangulated category with small coproducts. Suppose a small set of compact objects generates $\mathcal T$ as a localizing subcategory. Here $C$ is compact if $\mathcal T(C,-)$ preserves small coproducts, and localizing subcategories are thick triangulated subcategories closed under small coproducts.

Let $F:\mathcal T^{\mathrm{op}}\to\mathrm{Ab}$ be cohomological, so that a distinguished triangle $A\to B\to C\to A[1]$ gives an exact sequence $F(C)\to F(B)\to F(A)$. Suppose the maps induced by the coproduct inclusions are isomorphisms for every small family:

$$
F\Bigl(\coprod_i X_i\Bigr)\xrightarrow{(F(\iota_i))_i}\prod_i F(X_i).
$$

Then there is an object $R\in\mathcal T$ and an element $u\in F(R)$ such that the maps

$$
\mathcal T(X,R)\longrightarrow F(X),\qquad f\longmapsto F(f)(u),
$$

are natural isomorphisms of abelian groups. Conversely a functor represented by an object of $\mathcal T$ is cohomological and sends small coproducts to products.

## Proof sketch

Krause's perfect-generation criterion applies. Condition (PG1) is the localizing-generation hypothesis. For (PG2), compactness identifies the map tested by a generator $C$ on a coproduct of morphisms with the direct sum of the maps tested by $C$ on the individual morphisms. A direct sum of surjections is surjective. Theorem 5.1.1(1) therefore gives a natural isomorphism $\eta:\mathcal T(-,R)\cong F$. Put $u=\eta_R(1_R)$; naturality gives the displayed formula, equivalently by Yoneda on $\mathcal T^{\mathrm{op}}$ after forgetting the group structure. For the converse, exactness follows from applying $\mathcal T(-,R)$ to triangles and their rotations; the coproduct universal property gives the product comparison.

## Proof depends on

- [Yoneda lemma, applied to the opposite category](../categories-and-functors/yoneda-lemma.md)

## Background

The [triangulated-categories guide](curriculum/README.md) covers triangulated categories, exactness tested on triangles, and triangulated generation. The coproduct-closed generation condition above is distinct from generation by a thick envelope alone.

## Expansion

Represent coproduct-closed generation by the given compact objects and the comparisons on Hom groups. Check that these hypotheses imply perfect generation and identify the natural transformation represented by the universal element. Alternatively, construct the sequential representing object by the coproduct and cone argument in Stacks, Lemma 13.38.1.

## Sources

- Henning Krause, [*Localization theory for triangulated categories*](https://arxiv.org/pdf/0806.1324v2) ([published chapter](https://doi.org/10.1017/CBO9781139107075.005)), Theorem 5.1.1(1), author p. 24, and §5.3, author p. 25, for the compactly generated specialization.
- The Stacks Project, *Derived Categories*, [§13.37](https://stacks.math.columbia.edu/tag/09SM) for compact objects and [Lemma 13.38.1](https://stacks.math.columbia.edu/tag/0A8F) for Brown representability with the same variance.
- Pinned Mathlib: [`CategoryTheory.IsTriangulated`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/Triangulated.lean#L298), [`CategoryTheory.Pretriangulated.Triangle.yoneda_exact₂`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/Pretriangulated.lean#L246), and [`CategoryTheory.yonedaEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L716-L736) for the triangle and representable-functor conventions. Compactness and localizing generation use the definitions in Krause §5.3 and §5.1.
