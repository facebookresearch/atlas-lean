# The operadic envelope classifies algebra maps

For any infinity-operad $O$ and symmetric monoidal infinity-category $D$, canonical restriction induces

$$\operatorname{Fun}^{\otimes}(\operatorname{Env}(O),D)\simeq\operatorname{Alg}_{O}(D).$$

For $O=C^\otimes$ coming from a symmetric monoidal infinity-category, the right side is the category of lax symmetric monoidal functors $C\to D$.

## Proof sketch

Extend an operadic algebra to a finite tuple by tensoring its images in D. Operations in O and the algebra coherence define the morphisms of this extension. It is strong for disjoint union. Every envelope tuple is a tensor of singletons, so restriction and strong extension are inverse on objects, mapping spaces and their coherence.

## Depends on

- [The symmetric monoidal envelope of an infinity-operad](active-monoidal-envelope.md)
- [Algebra for an infinity-operad](../operadic-algebra.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), RemarkIII.3.5 p300, the full infinity-operad statement; PropositionsIII.3.2 andLemmaIII.3.3 pp297–299 supply the construction/proof.
