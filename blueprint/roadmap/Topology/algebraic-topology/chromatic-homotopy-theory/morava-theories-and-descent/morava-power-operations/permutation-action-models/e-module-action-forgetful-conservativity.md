# Forgetting a coherent action detects equivalences

Evaluation at the unique vertex BH→Mod_E is conservative on Fun(BH,Mod_E): an H-equivariant map is an equivalence if its underlying E-module map is an equivalence.

## Proof sketch

Represent the natural transformation by BH×Delta1→Mod_E. Group-action edges are equivalences, and the vertex component is an equivalence by assumption. Every mixed edge is equivalent to their composite, so all edges land in core(Mod_E). The transformation therefore lies in Fun(BH,core(Mod_E)), which is Kan by the groupoid-source core comparison. Its edge is invertible there and hence in Fun(BH,Mod_E).

## Depends on

- [Coherent group actions on E-modules](coherent-e-module-group-action.md)
- [The maximal core of a quasi-category is Kan](../../../../../simplicial-homotopy-theory/quasi-category-foundations/mapping-spaces-and-cores/quasi-category-core-is-kan.md)

## Proof depends on

- [Functor cores for a groupoid source](groupoid-functor-core.md)

## Sources

- T. Nikolaus and P. Scholze, On topological cyclic homology, Acta Mathematica221(2018)203–409; checked authorv2. — [source edition](https://arxiv.org/pdf/1707.01799v2), Definition I.1.2,p. 11; the action category is a functor infinity-category.
- J. Lurie, Higher Topos Theory, Princeton2009, corrected2012authorcopy. — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 1.2.5.3,pp. 35–36, the core defined by equivalence edges.
