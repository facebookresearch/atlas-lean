# Natural number object

Let $\mathcal C$ be a category with a terminal object $1$. A **natural number object** is
an object $N$ with arrows $0:1\to N$ and $s:N\to N$ such that, for every object $X$,
arrow $x:1\to X$ and endomorphism $f:X\to X$, there is a unique $h:N\to X$ satisfying

$$
h\circ0=x,\qquad h\circ s=f\circ h.
$$

The displayed universal property needs only a terminal object; no topos, choice,
well-pointedness or cartesian-closure assumption is part of it. A topos has a natural
number object when such data exist in its underlying category.

## Depends on

- [Category](../../categories-and-functors/category.md)
- [Terminal object](../../limits-and-colimits/shapes-of-limits/terminal-object.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §VI.1, diagrams (1)–(2) and equations (3), pp. 267–268: the universal recursion
  property, applied there to the underlying category of an elementary topos.
