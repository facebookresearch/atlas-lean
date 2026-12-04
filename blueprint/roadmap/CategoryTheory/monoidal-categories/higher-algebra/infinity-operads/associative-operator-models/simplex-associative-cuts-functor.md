# The associative operator functor from ordered cuts

There is a functor $\Delta^{\mathrm{op}}\to\mathrm{Ass}^{\otimes}$ sending a nonempty finite ordered set S to its pointed set of cuts. The basepoint identifies the two trivial cuts; the nonbasepoints are $S=S_1\sqcup S_2$ with both parts nonempty and every element of $S_1$ less than every element of $S_2$. Thus $[n]$ maps to $\langle n\rangle$. Pullback along a nondecreasing map gives the pointed cut map, with each nonbasepoint fiber ordered by inclusion of the first part of the source cut.

## Construction

Pullback preserves the cut condition. Cuts pulling back to a fixed nontrivial cut form a totally ordered fiber. Composition of pullbacks agrees with the lexicographic composition of those ordered fibers, giving the associative operator functor over Fin_*.

## Depends on

- [The ordered-fiber associative operator category](ordered-fiber-associative-operad.md)
- [Category](../../../../categories-and-functors/category.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), AppendixB, cut functor and ordered-fiber lift, p380.
