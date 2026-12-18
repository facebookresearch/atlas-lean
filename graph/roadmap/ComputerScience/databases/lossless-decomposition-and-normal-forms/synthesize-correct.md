# Correctness of 3NF synthesis

Let $A$ be a finite set of attributes, $D$ a type of values, $F$ a finite set of functional
dependencies over $A$, $G$ a list of functional dependencies whose set of entries is a minimal cover
of $F$, and $K$ a candidate key for $F$. Consider the decomposition synthesized from $G$ and $K$:
the scheme $K$ and the scheme $X \cup Y$ for each dependency $X \to Y$ of $G$. Then:

1. every scheme of the decomposition is in third normal form for $F$;
2. the decomposition is dependency-preserving for $F$;
3. every relation $r$ with values in $D$ over all of $A$ (each tuple defined on every attribute)
   that satisfies every dependency of $F$ is the natural join of its projections onto the schemes of
   the decomposition.

The decomposition always contains the key scheme $K$, and no attribute needs to occur in a
dependency of $G$. The algorithm of the source assumes that every attribute occurs in some
dependency of the cover, outputs the single scheme $A$ when the cover has a dependency $X \to \{a\}$
with $X \cup \{a\} = A$, and otherwise outputs the schemes $X \cup \{a\}$ and a key.

## Sources

- S. Abiteboul, R. Hull and V. Vianu,
  [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995
  (authors' web edition), Algorithm 11.2.13 (pp. 257–258) and Theorem 11.2.14 (p. 258).
