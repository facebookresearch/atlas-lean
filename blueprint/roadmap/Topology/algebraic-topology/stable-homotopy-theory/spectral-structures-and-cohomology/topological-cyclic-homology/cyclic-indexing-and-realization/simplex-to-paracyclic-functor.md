# The simplex embedding into paracyclic indexing

Let $\Delta$ be the category of nonempty finite linearly ordered sets and nondecreasing maps. Define

$$
j_\infty:\Delta\longrightarrow\Lambda_\infty,
\qquad S\longmapsto\mathbb Z\times S,
$$

In the full ordered-set model this uses lexicographic order and integer translation in the first coordinate. In the displayed skeleton, send $[n]$ to $\Gamma_{n+1}$ and, for $h:[n]\to[m]$, use the explicit periodic extension

$$
k+\frac{i}{n+1}\longmapsto k+\frac{h(i)}{m+1},\qquad k\in\mathbb Z,\quad0\le i\le n.
$$

These models agree through the unique ordered enumeration. A map $h:S\to S'$ is sent to $(k,s)\mapsto(k,h(s))$. Composing with the period-one quotient gives $j:\Delta\to\Lambda$. Thus $[n]=\{0,\ldots,n\}$ is sent to the cyclic object with $n+1$ points in a fundamental period.

## Construction

If $|S|=m$, enumeration identifies $\mathbb Z\times S$ with $\frac1m\mathbb Z$. The displayed map preserves order and translations, and preserves identities and composition. The quotient functor therefore supplies the cyclic embedding and its opposite used for simplicial restriction.

## Depends on

- [Category](../../../../../../CategoryTheory/categories-and-functors/category.md)
- [The paracyclic category](paracyclic-category.md)
- [Cyclic categories with a specified translation period](cyclic-period-quotient-category.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked published PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), AppendixB, simplex embedding and CorollaryB.2 discussion, printed p382.
