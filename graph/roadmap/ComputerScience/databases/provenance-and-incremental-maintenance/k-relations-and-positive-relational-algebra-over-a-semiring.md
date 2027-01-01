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

Boolean annotations record membership, natural numbers count multiplicities, and polynomials track provenance (Green, Karvounarakis and Tannen, §3 after Proposition 3.3 and §4, Definition 4.1) (not read; unverified).

## Sources

- T. J. Green, G. Karvounarakis and V. Tannen, *Provenance semirings*, PODS 2007, Definitions 3.1 and 3.2, Proposition 3.3 and Definition 4.1. <http://www.cs.ucdavis.edu/~green/papers/pods07.pdf>
