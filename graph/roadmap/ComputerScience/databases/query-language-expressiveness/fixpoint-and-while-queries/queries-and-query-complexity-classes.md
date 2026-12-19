# Queries and query complexity classes

Let $\mathrm{dom}$ be the underlying domain of constants. For an enumeration $\alpha$ of constants, the encoding $\mathrm{enc}_\alpha$ writes constants, tuples and instances as words over a finite alphabet: a tuple $(a_1, \dots, a_k)$ as $[\mathrm{enc}_\alpha(a_1)\#\cdots\#\mathrm{enc}_\alpha(a_k)]$; a relation $I(R)$ as the name $R$ followed by the encodings of its tuples in the lexicographic order induced by $\alpha$; and an instance as the concatenation of the encodings of its relations.

For database schemas $\mathbf R$ and $\mathbf S$, a mapping $q$ from instances over $\mathbf R$ to instances over $\mathbf S$ is *generic* if $\rho(q(I)) = q(\rho(I))$ for every instance $I$ and every permutation $\rho$ of $\mathrm{dom}$. A generic mapping $q$ is *computable* if some Turing machine, for every instance $I$ over $\mathbf R$ and every enumeration $\alpha$ of the active domain $\mathrm{adom}(I)$, does not terminate on input $\mathrm{enc}_\alpha(I)$ when $q(I)$ is undefined, and halts with output $\mathrm{enc}_\alpha(q(I))$ when $q(I)$ is defined. A *query* from $\mathbf R$ to a relation schema $S$ is a generic, computable partial mapping from instances over $\mathbf R$ to instances over $S$. It is *total* if it is defined on every instance over $\mathbf R$.

Queries name no constants: in the pages that use this definition, a query of one of the query languages of this folder (the fixpoint queries, the while queries and the queries of Datalog with negation) is one given by a formula or program that names no constants.

The *recognition problem* of a query $q$ is the language

$$\{\mathrm{enc}_\alpha(I)\#\mathrm{enc}_\alpha(u) \mid u \in q(I),\ \alpha \text{ an enumeration of } \mathrm{adom}(I)\},$$

which contains no word $\mathrm{enc}_\alpha(I)\#\mathrm{enc}_\alpha(u)$ for an instance $I$ on which $q$ is undefined. The (data) complexity of $q$ is the complexity of its recognition problem. For a Turing time or space complexity class $c$, the class $\mathrm{q}c$ consists of the queries, total or not, whose recognition problem is in $c$; in particular $\mathrm{qptime}$ and $\mathrm{qpspace}$ for $\mathrm{PTIME}$ and $\mathrm{PSPACE}$.

A query language $L$ *expresses* $\mathrm{q}c$ if the queries expressible in $L$ are exactly the queries of $\mathrm{q}c$. It is *complete with respect to* $c$ if each query expressible in $L$ is in $\mathrm{q}c$ and some query expressible in $L$ has a recognition problem that is complete for $c$. Completeness for $\mathrm{PTIME}$ is by log-space many-one reductions, and completeness for $\mathrm{PSPACE}$ by polynomial-time many-one reductions.

## Depends on

- [Polynomial time on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)
- [Polynomial space on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/pspace.md)
- [Log-space many-one reductions](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-red.md)
- [Polynomial-time many-one reducibility](../../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

None.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>: Section 2.2, the conventions for completeness ("p completeness: logspace reductions", "pspace completeness: ptime reductions"), p. 19; Section 16.1, the encoding $\mathrm{enc}_\alpha$ (p. 418), Definitions 16.1.3, 16.1.5 and 16.1.6 and "In the following, we will usually assume that queries have no constants unless explicitly stated" (pp. 419–421); Section 16.2, the recognition problem and the classes $\mathrm{q}c$ (p. 422); Section 16.3, expressing $\mathrm{q}c$ (p. 423) and Definition 16.3.1 with the qualification of completeness by the complexity of the reduction (p. 424); Definition 17.3.3, the term "total query" (p. 441).
