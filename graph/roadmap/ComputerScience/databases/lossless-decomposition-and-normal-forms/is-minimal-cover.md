# Minimal cover

Let $F$ and $G$ be finite sets of functional dependencies over a set $A$ of attributes with
decidable equality. The set $G$ is a minimal cover of $F$ when:

1. every dependency of $G$ has a right side with exactly one attribute;
2. $G$ is equivalent to $F$: $F$ derives every dependency of $G$ and $G$ derives every dependency of
   $F$, with Armstrong's axioms;
3. no dependency $g$ of $G$ is derivable from $G \setminus \{g\}$;
4. for every dependency $X \to Y$ of $G$ and every proper subset $X' \subsetneq X$, the dependency
   $X' \to Y$ is not derivable from $F$.

The source phrases condition 3 through subsets: no proper subset of $G$ derives every dependency of
$F$. Conditions 2 and 3 give that form, as
[No proper subset of a minimal cover implies the dependencies it covers](not-derives-of-ssubset.md)
states.

## Sources

- S. Abiteboul, R. Hull and V. Vianu,
  [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995
  (authors' web edition), Section 11.2, p. 257 (the definition of a minimal cover, conditions (a) to
  (d)).
