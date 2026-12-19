# Abstract semantics of continuous queries

Work over the time domain $\mathbb{N}$ with
[streams and time-varying relations](streams-and-time-varying-relations.md) over finite schemas.

Given any $k$-ary operator $O_r$ ($k \ge 1$) mapping finite bag relations over schemas
$U_1, \dots, U_k$ to a finite bag relation over a schema $U$ (in particular, the operators of
[Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md):
selection, projection, natural join, union and renaming), its **pointwise lift** to time-varying
relations is the operator $O_c$ mapping time-varying relations $R_1, \dots, R_k$ over
$U_1, \dots, U_k$ to the time-varying relation $R$ over $U$ given at each instant $\tau \in \mathbb{N}$
by

$$R(\tau) = O_r(R_1(\tau), \dots, R_k(\tau)).$$

The abstract semantics of continuous queries is built from three operator classes (with no primitive
stream-to-stream operators):

1. A **stream-to-relation** operator takes a stream $S$ over a finite schema $U$ and returns a
   time-varying relation $R$ over $U$ such that for every $\tau \in \mathbb{N}$, $R(\tau)$ depends
   only on $S$ up to $\tau$ (whenever two streams over $U$ have identical multiplicities at all
   timestamps $\tau' \le \tau$, their output relations agree at $\tau$).
2. A **relation-to-relation** operator takes $k \ge 1$ time-varying relations $R_1, \dots, R_k$
   over finite schemas $U_1, \dots, U_k$ and returns a time-varying relation $R$ over a finite
   schema $U$ such that for every $\tau \in \mathbb{N}$, $R(\tau)$ depends only on
   $R_1(\tau), \dots, R_k(\tau)$.
3. A **relation-to-stream** operator takes a time-varying relation $R$ over a finite schema $U$ and
   returns a stream $S$ over $U$ such that for every $\tau \in \mathbb{N}$, $S$ at $\tau$ depends
   only on $R$ up to $\tau$ (whenever two time-varying relations over $U$ agree at all instants
   $\tau' \le \tau$, their output streams agree at timestamp $\tau$).

Fix collections of stream-to-relation, relation-to-relation and relation-to-stream operators. A
**continuous query** $Q$ over base streams $S_1, \dots, S_n$ ($n \ge 0$) and base time-varying
relations $R_1, \dots, R_m$ ($m \ge 0$) is any type-consistent composition of operators from these
three classes, typed either as a relation-producing query $Q_R$ (a base relation, a
stream-to-relation operator applied to a stream-producing query, or a relation-to-relation operator
applied to $k \ge 1$ relation-producing queries of matching schemas) or as a stream-producing query
$Q_S$ (a base stream, or a relation-to-stream operator applied to a relation-producing query).

The **continuous semantics** (result of $Q$ at time $\tau \in \mathbb{N}$) is defined recursively on
the structure of $Q$:

- if $Q$ is stream-producing, yielding a stream $S$, its result at $\tau$ is the prefix $S$ up to
  $\tau$ produced by recursively applying the operators of $Q$ to $S_1, \dots, S_n$ up to $\tau$ and
  $R_1, \dots, R_m$ up to $\tau$ (with the elements newly emitted at $\tau$ given by $S$ at $\tau$);
- if $Q$ is relation-producing, yielding a time-varying relation $R$, its result at $\tau$ is the
  instantaneous relation $R(\tau)$ produced by recursively applying the operators of $Q$ to
  $S_1, \dots, S_n$ up to $\tau$ and $R_1, \dots, R_m$ up to $\tau$.

## Depends on

- [Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)
- [Streams and time-varying relations](streams-and-time-varying-relations.md)

## Proof depends on

None.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §5 (Definition 3, p. 125) and §6 (p. 126),
  doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §2 and §3.1–3.2 (Figures 1–3),
  doi:10.1145/1031570.1031572.
