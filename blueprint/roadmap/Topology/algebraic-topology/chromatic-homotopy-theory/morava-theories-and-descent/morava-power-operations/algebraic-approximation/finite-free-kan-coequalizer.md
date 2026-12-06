# The finite-free Kan-extension coequalizer

Let $I$ be essentially small, let $U:I\to C$ and $F:I\to D$ be functors of ordinary
categories, and suppose $D$ has the required coproducts and coequalizers. Use a small
full subcategory of $I$ containing a representative of each isomorphism class. On this
subcategory, for $q=0,1$, put

$$B_q(X)=\coprod_{I_0\to\cdots\to I_q,\ U I_q\to X}F(I_0).$$

Then $\operatorname{Lan}_UF(X)$ at $X$ is the coequalizer $B_1(X)\rightrightarrows B_0(X)$. The two maps respectively apply F to the first arrow and compose that arrow with the map to X. If U is fully faithful its Kan comparison $F\to(\operatorname{Lan}_UF)U$ is an isomorphism.

## Proof sketch

Maps from B0(X) are families indexed by arrows UI→X. Equalizing the two B1 maps says precisely that those families are natural on the comma category U/X, so the coequalizer is its colimit. This universal property is the natural-transformation universal property of Lan. For fully faithful U and X=UI, the comma category has the terminal identity object.

## Depends on

- [Category](../../../../../../CategoryTheory/categories-and-functors/category.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §4.1 and equation(1), p. 342 (arXiv v2 §4.1 and equation 4.2).
