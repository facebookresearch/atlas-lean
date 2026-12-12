# Composition of lenses

For lenses $l$ and $k$ over $V_\Omega$, the composite lens $l;k$ places them in sequence: for $c \ne \Omega$ and for
$a \ne \Omega$ respectively,

$$(l;k){\nearrow}\, c = k{\nearrow}(l{\nearrow} c), \qquad (l;k){\searrow}(a, c) = l{\searrow}\bigl(k{\searrow}(a,\, l{\nearrow} c),\, c\bigr),$$

and, as conventions 1 and 2 of the [missing-view placeholder](lenses-respecting-the-missing-view-placeholder.md)
require, $(l;k){\nearrow}\,\Omega = \Omega$ and $(l;k){\searrow}(\Omega, c) = \Omega$ for every $c \in V_\Omega$.

The view is extracted in two stages, and an edited view is first put by $k$ into the intermediate view $l{\nearrow} c$
and the result then put by $l$ into $c$. Each side of the two formulas is defined exactly when every application in
it is defined. If $l$ obeys convention 1, then for $a \ne \Omega$ the putback $(l;k){\searrow}(a, \Omega)$ uses $k$ to
put $a$ into $l{\nearrow}\,\Omega = \Omega$ and then $l$ to put the result into $\Omega$.

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Lenses respecting the missing-view placeholder](lenses-respecting-the-missing-view-placeholder.md)

## Sources

- J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, <https://doi.org/10.1145/1232420.1232424>; authors' final version, <https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf>, Section 4, "Composition" (pp. 12–13 of the authors' final version), and Section 3, "Dealing with Creation" (p. 11 there): "For brevity in the lens definitions below, we always assume that c ≠ Ω when defining l↗c and that a ≠ Ω when defining l↘(a, c), since the results in these cases are uniquely determined by these conventions."
