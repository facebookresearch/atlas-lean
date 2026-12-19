# Join dependencies and multivalued dependencies

Let $A$ be a finite set of attributes and $D$ a set of values, and let a relation be a finite set of [tuples](../../relational-algebra/tuple.md), each a partial assignment of values in $D$ to attributes. A *join dependency* $\bowtie[X_1, \dots, X_n]$ is given by a list of $n \ge 0$ sets of attributes $X_1, \dots, X_n \subseteq A$, its schemes. It *holds in* a relation $r$ when $r$ equals the [join of its projections](../../lossless-decomposition-and-normal-forms/join-projections.md), $r = \pi_{X_1}(r) \bowtie \dots \bowtie \pi_{X_n}(r)$; for $n = 0$ this join is the relation containing only the empty tuple.

## Remarks

The source's claims beyond the statement above.

The source states: "A join dependency (jd) over attribute set U is an expression of the form ⋈[X1, . . . , Xn], where X1, . . . , Xn ⊆ U and $\bigcup_{i=1}^{n} X_i$ = U." and "A jd σ is n-ary if the number of attribute sets involved in σ is n." (Definition 8.3.1); "The 2-ary jd's are also called multivalued dependencies (mvd's)."; and "If U is a set of attributes, then a multivalued dependency (mvd) over U is an expression of the form X ↠ Y, where X, Y ⊆ U. A relation I over U satisfies X ↠ Y if I ⊨ ⋈[XY, X(U − Y)]." (Definition 8.3.2), all on p. 170.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Definitions 8.3.1 and 8.3.2 (p. 170).
- R. Fagin, "Multivalued dependencies and a new normal form for relational databases", *ACM Trans. Database Syst.* 2(3) (1977) 262–278.
