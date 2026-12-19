# No proper subset of a minimal cover implies the dependencies it covers

Let $F$ and $G$ be finite sets of functional dependencies over a set $A$ of attributes with
decidable equality such that $G$ is a minimal cover of $F$. Then for every proper subset
$G' \subsetneq G$, some dependency of $F$ is not derivable from $G'$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu,
  [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995
  (authors' web edition), Section 11.2, p. 257, condition (c) of the definition of a minimal cover.
