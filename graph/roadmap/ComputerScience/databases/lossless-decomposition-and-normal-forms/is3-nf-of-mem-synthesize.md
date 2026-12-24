# Synthesis yields third normal form

Let $A$ be a finite set of attributes with decidable equality, $F$ a finite set of functional
dependencies over $A$, $G$ a list of functional dependencies whose set of entries is a minimal cover
of $F$, and $K$ a candidate key for $F$. Then every scheme of the decomposition synthesized from $G$
and $K$, that is, $K$ and the scheme $X \cup Y$ for each dependency $X \to Y$ of $G$, is in third
normal form for $F$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu,
  [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995
  (authors' web edition), Algorithm 11.2.13 (pp. 257–258) and the third normal form part of Theorem
  11.2.14 (p. 258), for the variant of the algorithm and of third normal form described in
  [Correctness of 3NF synthesis](synthesize-correct.md).
