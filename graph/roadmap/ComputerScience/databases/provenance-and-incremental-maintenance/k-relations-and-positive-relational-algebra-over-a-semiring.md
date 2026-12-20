# K-relations and positive relational algebra over a semiring

Fix a set $A$ of attribute names and a set $D$ of values, neither necessarily finite. A tuple over a finite heading $S \subseteq A$ is a [tuple](../relational-algebra/tuple.md) defined exactly on the attributes in $S$. For a set $K$ with a distinguished element $0$, a $K$-relation over $S$ is a function from tuples over $S$ to $K$ whose support, the set of tuples with value different from $0$, is finite.

Let $(K, +, \cdot, 0, 1)$ be a commutative semiring. The positive relational algebra acts on $K$-relations as follows:

- the empty $K$-relation over $S$ has value $0$ at every tuple;
- the union of two $K$-relations over $S$ adds their values at each tuple;
- the projection of $R$ over $S$ to a heading $T \subseteq S$ has, at a tuple $t$ over $T$, the sum of the values $R(u)$ over the tuples $u$ of the support of $R$ whose restriction to $T$ is $t$;
- the selection of $R$ by a predicate $p$ on tuples over $S$ keeps $R(t)$ where $p(t)$ holds and gives $0$ elsewhere;
- the natural join of $R$ over $S$ and $R'$ over $T$ is the $K$-relation over $S \cup T$ whose value at $t$ is $R(t|_S) \cdot R'(t|_T)$;
- the renaming of $R$ over $S$ along a bijection $e : S \to T$ is the $K$-relation over $T$ whose value at a tuple $t$ is $R$ at the tuple over $S$ that gives each $a \in S$ the value $t(e(a))$.

All six operations give $K$-relations, that is, results with finite support.

## Remarks

The source's claims beyond the statement above.

The source states: "This definition generalizes the definitions of RA+ for the motivating examples we saw. Indeed, for (B, ∨, ∧, false, true) we obtain the usual RA+ with set semantics. For (N, +, ·, 0, 1) it is RA+ with bag semantics." (Section 3, after Proposition 3.3), and, for the set X of tuple ids of a database instance I: "The positive algebra provenance semiring for I is the semiring of polynomials with variables (a.k.a. indeterminates) from X and coefficients from N, with the operations defined as usual" (Section 4, Definition 4.1).

## Sources

- T. J. Green, G. Karvounarakis and V. Tannen, *Provenance semirings*, PODS 2007, Definitions 3.1 and 3.2, Proposition 3.3 and Definition 4.1. <http://www.cs.ucdavis.edu/~green/papers/pods07.pdf>
