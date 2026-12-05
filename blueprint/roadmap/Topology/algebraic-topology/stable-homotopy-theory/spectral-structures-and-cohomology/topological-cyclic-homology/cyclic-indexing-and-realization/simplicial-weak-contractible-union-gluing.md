# Weakly contractible simplicial subcomplexes glue

Let $A,B$ be simplicial subsets of a simplicial set, and assume $A$, $B$, and $A\cap B$ are weakly contractible. Then $A\cup B$ is weakly contractible. Weak contractibility is understood in the Kan–Quillen sense, equivalently after geometric realization.

## Proof sketch

The union is the pushout of the two simplicial monomorphisms from the intersection. In the Kan–Quillen model structure these are cofibrations. Since the intersection and $B$ are weakly contractible, their inclusion is a trivial cofibration; its pushout gives a weak equivalence $A\to A\cup B$.

## Depends on

- [Geometric realization of a simplicial set](../../../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)

## Expansion

- Construct the Kan–Quillen cofibration and trivial-cofibration pushout comparison in the chosen simplicial-set model.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), TheoremB.3 proof, p383, simplicial-monomorphism pushout argument.
