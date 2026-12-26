# Correctness of 3NF synthesis

Let $A$ be a finite set of attributes with decidable equality, $D$ a type of values with decidable
equality, $F$ a finite set of functional dependencies over $A$, $G$ a list of functional
dependencies whose set of entries is a minimal cover of $F$, and $K$ a candidate key for $F$.
Consider the decomposition synthesized from $G$ and $K$: the scheme $K$ and the scheme
$X \cup Y$ for each dependency $X \to Y$ of $G$. Then:

1. every scheme $S$ of the decomposition is in third normal form for $F$, a condition checked
   against every dependency derivable from $F$ whose attributes lie in $S$;
2. the decomposition is dependency-preserving for $F$: every dependency of $F$ is derivable from
   the union, over the schemes $S$ of the decomposition, of the sets of dependencies $X \to Y$
   derivable from $F$ with $X, Y \subseteq S$;
3. every finite relation $r$ with values in $D$ over all of $A$ (a finite set of tuples, each
   defined on every attribute) that satisfies every dependency of $F$ is the natural join of its
   projections onto the schemes of the decomposition.

The decomposition always contains the key scheme $K$, and no attribute needs to occur in a
dependency of $G$. The algorithm of the source assumes that every attribute occurs in some
dependency of the cover, outputs the single scheme $A$ when the cover has a dependency $X \to \{a\}$
with $X \cup \{a\} = A$, and otherwise outputs the schemes $X \cup \{a\}$ and a key. Its output
schemes carry dependencies: each scheme $X \cup \{a\}$ comes with the dependency $X \to \{a\}$ and
the key scheme with none. The schemes here are plain sets of attributes, and third normal form is
checked for each of them against all dependencies derivable from $F$ within it.

## Sources

- S. Abiteboul, R. Hull and V. Vianu,
  [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995
  (authors' web edition), Algorithm 11.2.13 (pp. 257–258) and Theorem 11.2.14 (p. 258).
