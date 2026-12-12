# Composition of lenses

For lenses $l$ and $k$, the composite lens $l;k$ places them in sequence:

$$(l;k){\nearrow}\, c = k{\nearrow}(l{\nearrow} c), \qquad (l;k){\searrow}(a, c) = l{\searrow}\bigl(k{\searrow}(a,\, l{\nearrow} c),\, c\bigr).$$

The view is extracted in two stages, and an edited view is first put by $k$ into the intermediate view $l{\nearrow} c$
and the result then put by $l$ into $c$. Each side is defined exactly when every application in it is defined. With
the [missing-view placeholder](lenses-respecting-the-missing-view-placeholder.md), $(l;k){\searrow}(a, \Omega)$ uses
$k$ to put $a$ into $l{\nearrow}\,\Omega = \Omega$ and then $l$ to put the result into $\Omega$.

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Lenses respecting the missing-view placeholder](lenses-respecting-the-missing-view-placeholder.md)

## Sources

- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, <https://doi.org/10.1145/1232420.1232424>; authors' final version, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf>, Section 4, "Composition" (pp. 12–13).
