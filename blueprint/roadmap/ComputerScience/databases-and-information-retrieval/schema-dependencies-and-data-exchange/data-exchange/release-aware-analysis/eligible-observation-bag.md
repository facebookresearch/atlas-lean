# An eligible bag of observations

An observation survives when at least one grant matches it. How many grants witness the match does not change how many copies of the observation survive.

Let $M$ be a finite bag of observations with multiplicities $m(o)$ and a total unit key $k(o)$. Let $G$ be a finite bag of grants $(a,q,b,e)$: unit, purpose, start and end. Keys and purposes have ordinary two-valued equality; times belong to one linearly ordered clock, with $b\le e$. Fix a time $t$ and a purpose $p$. Define

$$
 A_G(a,t,p)\iff \exists (a',q,b,e)\in G,\quad a'=a\ \land\ q=p\ \land\ b\le t<e.
$$

Membership in the grant bag means positive multiplicity. The **eligible bag** $E(M,G,t,p)$ has multiplicity $m(o)$ if $A_G(k(o),t,p)$ and zero otherwise. It is finite since its support is contained in that of $M$.

## Reading the predicate

This is a correlated existence test, not a join followed by `DISTINCT`: two genuine input occurrences may be equal after projection and still both contribute. The interval is half open; an empty interval never matches. Time here is the time of the query, not the acquisition time of the observation. Keys, intervals and purposes are stipulated inputs to this mathematical model.

## Depends on

- [Bag relations and bag relational algebra](../../../relational-model-and-query-languages/bags-and-nulls/bag-relations-and-bag-relational-algebra.md)

## Proof depends on

None.

## Sources

- [PostgreSQL 16, §9.23.1, `EXISTS`](https://www.postgresql.org/docs/16/functions-subquery.html): the correlated example gives at most one output per outer row even with several matches. [§8.17.3, inclusive and exclusive bounds](https://www.postgresql.org/docs/16/rangetypes.html) supplies the interval convention. The matching columns here are an example, not a policy prescribed by SQL.
- [Green, Karvounarakis and Tannen, *Provenance Semirings* (2007), §3, Definitions 3.1–3.2](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf): finite support and selection on natural-number annotations.
