# Prime attribute

Let $F$ be a finite set of functional dependencies over a set $A$ of attributes with decidable
equality, and let $S$ be a scheme, a finite set of attributes. An attribute $a$ is prime in $S$ for
$F$ when $a$ belongs to some key of $S$ for $F$, that is, to some set $K \subseteq S$ such that $F$
derives $K \to S$ and derives $K' \to S$ for no proper subset $K' \subsetneq K$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu,
  [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995
  (authors' web edition), Section 11.2, p. 257, where such an attribute is called a key attribute.
