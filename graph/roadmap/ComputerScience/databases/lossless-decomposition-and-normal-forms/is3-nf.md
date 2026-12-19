# Third normal form

Let $F$ be a finite set of functional dependencies over a set $A$ of attributes with decidable
equality, and let $S$ be a scheme, a finite set of attributes. The scheme $S$ is in third normal
form for $F$ when, for every set $X \subseteq S$ (the empty set included) and every attribute
$a \in S$ with $a \notin X$ such that $F$ derives $X \to \{a\}$ with Armstrong's axioms, either $F$
derives $X \to S$ ($X$ is a superkey of $S$) or $a$ is prime in $S$ for $F$ (it belongs to some key
of $S$ for $F$).

## Sources

- S. Abiteboul, R. Hull and V. Vianu,
  [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995
  (authors' web edition), Definition 11.2.11, p. 257, applied to the scheme $S$ with the
  dependencies derivable from $F$ between attributes of $S$.
