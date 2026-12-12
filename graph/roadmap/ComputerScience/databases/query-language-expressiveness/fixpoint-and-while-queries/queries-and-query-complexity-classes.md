# Queries and query complexity classes

Let $\mathrm{dom}$ be the underlying domain of constants. For an enumeration $\alpha$ of constants, the encoding $\mathrm{enc}_\alpha$ writes constants, tuples and instances as words over a finite alphabet: a tuple $(a_1, \dots, a_k)$ as $[\mathrm{enc}_\alpha(a_1)\#\cdots\#\mathrm{enc}_\alpha(a_k)]$; a relation $I(R)$ as the name $R$ followed by the encodings of its tuples in the lexicographic order induced by $\alpha$; and an instance as the concatenation of the encodings of its relations.

For database schemas $\mathbf R$ and $\mathbf S$ and a finite set $C$ of constants, a mapping $q$ from instances over $\mathbf R$ to instances over $\mathbf S$ is *$C$-generic* if $\rho(q(I)) = q(\rho(I))$ for every instance $I$ and every permutation $\rho$ of $\mathrm{dom}$ that is the identity on $C$; it is *generic* if this holds with $C = \varnothing$. A generic mapping $q$ is *computable* if some Turing machine, for every instance $I$ over $\mathbf R$ and every enumeration $\alpha$ of the active domain $\mathrm{adom}(I)$, does not terminate on input $\mathrm{enc}_\alpha(I)$ when $q(I)$ is undefined, and halts with output $\mathrm{enc}_\alpha(q(I))$ when $q(I)$ is defined. A *query* from $\mathbf R$ to a relation schema $S$ is a generic, computable partial mapping from instances over $\mathbf R$ to instances over $S$.

The *recognition problem* of a query $q$ is the language

$$\{\mathrm{enc}_\alpha(I)\#\mathrm{enc}_\alpha(u) \mid u \in q(I),\ \alpha \text{ an enumeration of } \mathrm{adom}(I)\},$$

and the (data) complexity of $q$ is the complexity of its recognition problem. For a Turing time or space complexity class $c$, the class $\mathrm{q}c$ consists of the queries whose recognition problem is in $c$; in particular $\mathrm{qptime}$ and $\mathrm{qpspace}$ for the classes ptime and pspace.

A query language $L$ *expresses* $\mathrm{q}c$ if the queries expressible in $L$ are exactly the queries of $\mathrm{q}c$. It is *complete with respect to* $c$ if each query expressible in $L$ is in $\mathrm{q}c$ and some query expressible in $L$ has a recognition problem that is complete for $c$.

## Depends on

- [Polynomial time on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)
- [Polynomial space on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/pspace.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Section 16.1, the encoding $\mathrm{enc}_\alpha$ (p. 418) and Definitions 16.1.3, 16.1.5 and 16.1.6 (pp. 419–421); Section 16.2, the recognition problem and the classes $\mathrm{q}c$ (p. 422); Section 16.3, expressing $\mathrm{q}c$ (p. 423) and Definition 16.3.1 (p. 424).
