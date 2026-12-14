# A binary decomposition is lossless exactly when its multivalued dependency holds

Let $A$ be a finite type of attributes and $D$ a type of values, let $R_1, R_2$ be finite sets of attributes, and let $r$ be any finite set of [tuples](../../relational-algebra/tuple.md) (partial assignments of values in $D$ to attributes). Then

$$r = \pi_{R_1}(r) \bowtie \pi_{R_2}(r) \iff r \models R_1 \cap R_2 \twoheadrightarrow R_1 \text{ over } R_1 \cup R_2 ,$$

where $\pi$ is [projection](../../relational-algebra/project.md) and $\bowtie$ is [natural join](../../relational-algebra/join.md). Here the [multivalued dependency](join-dependencies-and-multivalued-dependencies.md) $X \twoheadrightarrow Y$ holds in $r$ over a set $U$ of attributes when $r = \pi_{X \cup Y}(r) \bowtie \pi_{X \cup (U \setminus Y)}(r)$.

## Related topics

- [Heath's theorem](../../lossless-decomposition-and-normal-forms/join-project-eq-of-holds-in.md): if $r$ is a relation over $R_1 \cup R_2$ (every tuple defined exactly on $R_1 \cup R_2$) in which the [functional dependency](../../functional-dependencies/fd.md) $R_1 \cap R_2 \to R_1$ [holds](../../functional-dependencies/holds-in.md), then $r$ is the natural join of its projections onto $R_1$ and $R_2$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Definitions 8.3.1 and 8.3.2 (p. 170), Proposition 8.2.2 (p. 164) and rule FMVD1 of Theorem 8.3.5 (p. 172). The statement above, for any finite set of tuples and with right side $R_1$, is derived here.
- R. Fagin, "Multivalued dependencies and a new normal form for relational databases", *ACM Trans. Database Syst.* 2(3) (1977) 262–278, where multivalued dependencies are introduced as the condition for a lossless decomposition into two projections.
