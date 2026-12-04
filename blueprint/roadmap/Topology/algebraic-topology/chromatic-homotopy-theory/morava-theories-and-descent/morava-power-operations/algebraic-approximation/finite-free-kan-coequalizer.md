# The finite-free Kan-extension coequalizer

Let I be essentially small, U:I→C and F:I→D functors of ordinary categories, with D admitting the required coproducts and coequalizers. Put

$$
B_q(X)=\coprod_{I_0\to\cdots\to I_q,\ U I_q\to X}F(I_0).
$$

Then $\operatorname{Lan}_UF(X)$ is the coequalizer $B_1(X)\rightrightarrows B_0(X)$. The two maps respectively apply F to the first arrow and compose that arrow with the map to X. If U is fully faithful its Kan comparison $F\to(\operatorname{Lan}_UF)U$ is an isomorphism.

## Proof sketch

Maps from B0(X) are families indexed by arrows UI→X. Equalizing the two B1 maps says precisely that those families are natural on the comma category U/X, so the coequalizer is its colimit. This universal property is the natural-transformation universal property of Lan. For fully faithful U and X=UI, the comma category has the terminal identity object.

## Depends on

- [Ordinary left Kan universal property](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/ordinary-kan-extensions/left-kan-extension.md)

## Proof depends on

- [Diagram colimit coproduct/coequalizer](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/ordinary-kan-extensions/colimit-coproduct-coequalizer.md)
- [Pointwise left Kan functor](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/ordinary-kan-extensions/pointwise-left-kan-construction.md)
- [Comma-colimit universal property](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/ordinary-kan-extensions/pointwise-left-kan-universal-property.md)
- [Fully faithful unit comparison](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/ordinary-kan-extensions/fully-faithful-kan-unit.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §4.1 and equation(1), p.342 (arXiv v2 §4.1 and equation4.2)..
