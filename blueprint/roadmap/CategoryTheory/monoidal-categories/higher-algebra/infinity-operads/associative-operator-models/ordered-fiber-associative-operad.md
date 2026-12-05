# The ordered-fiber associative operator category

Define $\mathrm{Ass}^{\otimes}$ as follows. Objects are finite pointed sets. A morphism $S\to T$ is a basepoint-preserving function $f$, together with a linear ordering on every fiber $f^{-1}(t)$ for $t\ne *_T$. The fiber over the basepoint has no ordering requirement. For $S\xrightarrow f T\xrightarrow g U$, order $(gf)^{-1}(u)$ by first ordering $g^{-1}(u)$, then ordering each fiber of $f$.

The forgetful functor $\mathrm{Ass}^{\otimes}\to\mathrm{Fin}_*$ retains the pointed function. Its inert morphisms have singleton fibers over nonbasepoints. The nerve with this inert structure is the associative infinity-operad used for ordered multiplication. Write $\mathrm{Ass}^{\otimes}_{\mathrm{act}}=\mathrm{Ass}^{\otimes}\times_{\mathrm{Fin}_*}\mathrm{Fin}$, where $\mathrm{Fin}\to\mathrm{Fin}_*$ adds a disjoint basepoint.

## Construction

Lexicographic concatenation of ordered fibers is associative and gives singleton identity fibers. Inert pointed maps have their unique singleton orderings. Independent ordered fibers give the operadic Segal mapping condition; the nerve of this operator category carries the specified associative operations and their coherence.

## Depends on

- [Category](../../../../categories-and-functors/category.md)
- [Infinity-operad in the finite-pointed-set presentation](../infinity-operad.md)
- [Nerve of a category](../../../../../Topology/simplicial-homotopy-theory/nerve-of-category.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked published PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), AppendixB, associative operator category and ordered composition, printed pp379–380; active part in PropositionB.1, p381.
