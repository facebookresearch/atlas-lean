# Minimal-cover algorithm

Let $l$ be a list of functional dependencies over a finite set $A$ of attributes with decidable
equality, $F_l$ the set of its dependencies, and $\mathit{attrs}$ a list of attributes. The
minimal-cover algorithm runs three steps:

1. it [splits the right sides](split-rhs.md) of $l$ along $\mathit{attrs}$;
2. it replaces each resulting dependency $X \to \{a\}$ by $X' \to \{a\}$, where $X'$ is obtained by
   [removing extraneous left attributes](reduce-lhs.md) from $X$ for $F_l$, the right side $\{a\}$
   and the list $\mathit{attrs}$;
3. it [removes redundant dependencies](remove-redundant.md) from the resulting list, starting with
   an empty kept list.

When $\mathit{attrs}$ lists every attribute, the output is a minimal cover of $F_l$ ([the
minimal-cover algorithm is correct](is-minimal-cover-minimal-cover.md)). An attribute of a right
side that does not occur in $\mathit{attrs}$ is dropped in the first step.

## Remarks

The source's claims beyond the statement above. Abiteboul, Hull and Vianu note that a minimal cover can
be computed in polynomial time and leave the algorithm as an exercise (Section 11.2, p. 257, and
Exercise 11.16, p. 268, which credits Maier).

## Sources

- S. Abiteboul, R. Hull and V. Vianu,
  [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995
  (authors' web edition), Section 11.2, p. 257, and Exercise 11.16, p. 268.
