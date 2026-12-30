# Fourth normal form

Let $U$ be a finite set of attributes, $D$ a set of values, and $\Sigma$ a finite set of functional, multivalued and join dependencies over $U$; a set of dependencies over $U$ *implies* a dependency over $U$ when the dependency holds in every finite relation over $U$ with values in $D$ that satisfies the set, written $\models$. The
conditions below only test the functional and multivalued dependencies that $\Sigma$ implies, so they apply unchanged when
$\Sigma$ contains join dependencies. The schema
$(U, \Sigma)$ is in *fourth normal form* (4NF) when

1. whenever $\Sigma \models X \to Y$ and $Y \not\subseteq X$, then $\Sigma \models X \to U$; and
2. whenever $\Sigma \models X \twoheadrightarrow Y$, $Y \not\subseteq X$ and $X \cup Y \ne U$, then $\Sigma \models X \to U$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Definition 11.2.2 (p. 252); its condition (b) as printed omits $X \cup Y \ne U$, which is restored here as in Fagin's definition, consistent with the book's Definition 8.3.2 (p. 170) and Exercise 11.7.
- R. Fagin, "Multivalued dependencies and a new normal form for relational databases", *ACM Trans. Database Syst.* 2(3) (1977) 262–278.
