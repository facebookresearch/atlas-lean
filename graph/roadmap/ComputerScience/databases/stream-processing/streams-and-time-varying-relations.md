# Streams and time-varying relations

Fix the discrete, linearly ordered time domain $\mathbb{N} = \{0, 1, 2, \dots\}$, where $0$ is the
earliest time instant. Let $A$ be a type of attributes, $D$ a type of values, and $U$ a finite set
of attributes (a schema). As in
[Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md),
write $\operatorname{Tup}(U)$ for the type of tuples defined exactly on $U$, and define a bag
relation on $U$ to be a finitely supported function $\operatorname{Tup}(U) \to \mathbb{N}$. Neither
$A$ nor $D$ need be finite.

A **stream** $S$ over schema $U$ is a (possibly infinite) bag (multiset) of elements
$(s, \tau) \in \operatorname{Tup}(U) \times \mathbb{N}$, represented by a multiplicity function
$m_S : \operatorname{Tup}(U) \times \mathbb{N} \to \mathbb{N}$, such that for every
$\tau \in \mathbb{N}$ the set $\{s \in \operatorname{Tup}(U) : m_S(s, \tau) \ne 0\}$ is finite.
The timestamp $\tau$ is not an attribute of $U$. For each $\tau \in \mathbb{N}$:

- *$S$ at $\tau$* is the finite bag relation on $U$ given by $s \mapsto m_S(s, \tau)$;
- *$S$ up to $\tau$* is the bag of elements of $S$ with timestamp at most $\tau$, given by
  $(s, \tau') \mapsto m_S(s, \tau')$ for $\tau' \le \tau$ and $0$ for $\tau' > \tau$.

A **time-varying relation** (or simply **relation**) $R$ over schema $U$ is a map sending each time
instant $\tau \in \mathbb{N}$ to a finite bag relation $R(\tau)$ on $U$, called the
*instantaneous relation* at $\tau$. For each $\tau \in \mathbb{N}$:

- *$R$ at $\tau$* is the instantaneous bag relation $R(\tau)$;
- *$R$ up to $\tau$* is the finite family $(R(\tau'))_{0 \le \tau' \le \tau}$.

## Depends on

- [Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)

## Proof depends on

None.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §4 (Definitions 1 and 2, p. 124) and §5
  (p. 125), doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 (Definitions 2.1 and 2.2) and §3.1,
  doi:10.1145/1031570.1031572.
