# Key of a scheme

Let $F$ be a finite set of functional dependencies over a set $A$ of attributes with decidable
equality, and let $S$ be a scheme, a finite set of attributes. A set $K$ of attributes is a key of
$S$ for $F$ when $K \subseteq S$, the dependency $K \to S$ is derivable from $F$ with Armstrong's
axioms, and $K' \to S$ is derivable from $F$ for no proper subset $K' \subsetneq K$. In other words,
$K$ is a subset of $S$ that determines $S$ under $F$ and is minimal for inclusion with this
property.

## Sources

- S. Abiteboul, R. Hull and V. Vianu,
  [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995
  (authors' web edition), Section 11.2, p. 257 (superkeys and keys of an fd schema).
