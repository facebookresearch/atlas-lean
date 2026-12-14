# Project-join normal form

Let $A$ be a finite set of attributes, $D$ a set of values and $U \subseteq A$ a schema. A [relation over $U$](../../relational-algebra/is-over-2.md) is a finite set of [tuples](../../relational-algebra/tuple.md) with values in $D$, each defined on exactly the attributes in $U$. Let $F$ be a finite set of [functional dependencies](../../functional-dependencies/fd.md) and $J$ a finite set of [join dependencies](join-dependencies-and-multivalued-dependencies.md); a multivalued dependency $X \twoheadrightarrow Y$ enters $J$ as its binary join dependency $\bowtie[X \cup Y, X \cup (U \setminus Y)]$. A join dependency $\bowtie[X_1, \dots, X_n]$ is over $U$ when $X_1 \cup \dots \cup X_n = U$, and it holds in a relation $r$ when $r$ is the [join of its projections](../../lossless-decomposition-and-normal-forms/join-projections.md) onto $X_1, \dots, X_n$ (the join over no projections is the relation consisting of the empty tuple).

$F$ and $J$ *imply* a functional dependency $X \to Y$ (respectively a join dependency $j$) over $U$, for values in $D$, when every join dependency of $J$ is over $U$, $X, Y \subseteq U$ (respectively $j$ is over $U$), and $X \to Y$ [holds](../../functional-dependencies/holds-in.md) (respectively $j$ holds) in every relation over $U$ that [satisfies $F$ on $U$](../../lossless-decomposition-and-normal-forms/satisfies-on.md) (every dependency with both sides in $U$ derivable from $F$ by Armstrong's axioms holds) and in which every join dependency of $J$ holds. For $D = \mathbb{N}$ this is implication over a countably infinite domain.

The schema $U$ with $F$ and $J$ is in *project-join normal form* (PJ/NF), for values in $D$, when every join dependency of $J$ is over $U$, and every join dependency over $U$ implied by $F$ and $J$ holds in every relation $r$ over $U$ in which every key dependency $X \to U$, with $X \subseteq U$, implied by $F$ and $J$ holds.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Exercise 11.6 (p. 267), crediting the notion to Fagin (1979).
- R. Fagin, "Normal forms and relational database operators", *Proceedings of ACM SIGMOD*, 1979 (project-join normal form).
