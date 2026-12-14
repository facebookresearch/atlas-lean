# Fourth normal form

Let $U$ be a finite set of attributes and $D$ a set of values, possibly empty or with one element. Let $F$ be a finite set of [functional dependencies](../../functional-dependencies/fd.md) and $J$ a finite set of [join dependencies](join-dependencies-and-multivalued-dependencies.md) over $U$, a multivalued dependency $X \twoheadrightarrow Y$ entering $J$ as the binary join dependency $\bowtie[XY, X(U \setminus Y)]$, and write $\Sigma = F \cup J$. For a functional or join dependency $\sigma$ over $U$, $\Sigma \models \sigma$ means that $\sigma$ [holds](../../functional-dependencies/holds-in.md) in every finite relation over $U$ with values in $D$ that satisfies every join dependency of $J$ and every functional dependency $X \to Y$ with $X, Y \subseteq U$ derivable from $F$ by Armstrong's axioms; for $D = \mathbb{N}$ this is the implication of the source. The schema $(U, \Sigma)$ is in *fourth normal form* (4NF) when, for all $X, Y \subseteq U$ with $Y \not\subseteq X$,

1. if $\Sigma \models X \to Y$, then $\Sigma \models X \to U$; and
2. if $X \cup Y \ne U$ and $\Sigma \models X \twoheadrightarrow Y$, then $\Sigma \models X \to U$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Definition 11.2.2 (p. 252); its condition (b) as printed omits $X \cup Y \ne U$, which is restored here as in Fagin's definition, consistent with the book's Definition 8.3.2 (p. 170) and Exercise 11.7. Its implication is over a countably infinite domain (Section 3.1); the definition above, for any set $D$ of values, is not in the source.
- R. Fagin, "Multivalued dependencies and a new normal form for relational databases", *ACM Trans. Database Syst.* 2(3) (1977) 262–278.
