# Causality and finite-bag well-definedness of CQL continuous queries

Let $A$ be a type of attributes and $D$ a type of values, and work over the discrete time domain
$\mathbb{N}$ with [streams and time-varying relations](streams-and-time-varying-relations.md) over
finite schemas.

1. Each CQL window operator maps every stream $S$ over a finite schema $U$ to a time-varying
   relation $R$ over $U$ (so $R(\tau)$ has finite support for every $\tau \in \mathbb{N}$) whose
   instantaneous relation $R(\tau)$ depends only on $S$ up to $\tau$:
   - the [time-based sliding window](time-based-sliding-window.md) $S\,[\mathrm{Range}\;\omega]$ for
     any $\omega \in \mathbb{N}$, together with the Now ($\omega = 0$) and Unbounded
     ($\omega = \infty$) windows;
   - the [tuple-based sliding window](tuple-based-sliding-window.md) $S\,[\mathrm{Rows}\;N]$ for any
     positive integer $N \ge 1$ and fixed tie-breaking rule $\rho$, together with the Unbounded
     window ($N = \infty$);
   - the [partitioned sliding window](partitioned-sliding-window.md)
     $S\,[\mathrm{Partition\;By}\;K\;\mathrm{Rows}\;N]$ for any attribute subset $K \subseteq U$,
     positive integer $N \ge 1$ and tie-breaking rule $\rho$.
2. Each pointwise lift (as in
   [Abstract semantics of continuous queries](abstract-semantics-of-continuous-queries.md)) of a
   positive bag relational algebra operator from
   [Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)
   (selection, projection, natural join, union and renaming) maps time-varying relations of matching
   schemas to a time-varying relation (finite support at every $\tau \in \mathbb{N}$) whose value at
   $\tau$ depends only on the input instantaneous relations at $\tau$.
3. Each CQL [relation-to-stream operator](relation-to-stream-operators.md) ($\mathrm{Istream}$,
   $\mathrm{Dstream}$ and $\mathrm{Rstream}$) maps every time-varying relation $R$ over a finite
   schema $U$ to a stream $S$ over $U$ (so $S$ at $\tau$ has finite support for every
   $\tau \in \mathbb{N}$) whose elements at $\tau$ depend only on $R$ up to $\tau$.
4. Consequently, every type-consistent continuous query $Q$ built from any operators in the three
   causal classes of
   [Abstract semantics of continuous queries](abstract-semantics-of-continuous-queries.md) (in
   particular, the concrete CQL operators of items 1 to 3 above) over base streams
   $S_1, \dots, S_n$ ($n \ge 0$) and base time-varying relations $R_1, \dots, R_m$ ($m \ge 0$) is
   well defined and causal: for every instant $\tau \in \mathbb{N}$,
   - if $Q$ is relation-producing, its output is a time-varying relation $R$ whose instantaneous bag
     relation $R(\tau)$ has finite support and depends only on $S_1, \dots, S_n$ up to $\tau$ and
     $R_1, \dots, R_m$ up to $\tau$;
   - if $Q$ is stream-producing, its output is a stream $S$ with finite support at every timestamp
     $\tau$ (hence finite prefix $S$ up to $\tau$) such that $S$ at $\tau$ and $S$ up to $\tau$
     depend only on $S_1, \dots, S_n$ up to $\tau$ and $R_1, \dots, R_m$ up to $\tau$.

## Depends on

- [Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md)
- [Streams and time-varying relations](streams-and-time-varying-relations.md)
- [Time-based sliding window](time-based-sliding-window.md)
- [Tuple-based sliding window](tuple-based-sliding-window.md)
- [Partitioned sliding window](partitioned-sliding-window.md)
- [Relation-to-stream operators (Istream, Dstream, Rstream)](relation-to-stream-operators.md)
- [Abstract semantics of continuous queries](abstract-semantics-of-continuous-queries.md)

## Proof depends on

- [Bag relations and bag relational algebra](../bags-and-nulls/bag-relations-and-bag-relational-algebra.md),
  for finite support of the positive bag relational algebra operators
- [Streams and time-varying relations](streams-and-time-varying-relations.md), for finite support
  at each timestamp and prefix restrictions of base streams and relations
- [Time-based sliding window](time-based-sliding-window.md), for the finite-sum window formula
- [Tuple-based sliding window](tuple-based-sliding-window.md), for boundary-timestamp selection
  and tie-breaking on finite prefixes
- [Partitioned sliding window](partitioned-sliding-window.md), for substream partitioning and
  disjoint bag union
- [Relation-to-stream operators (Istream, Dstream, Rstream)](relation-to-stream-operators.md), for
  one-step dependence on $R(\tau)$ and $R_{\mathrm{prev}}(\tau)$
- [Abstract semantics of continuous queries](abstract-semantics-of-continuous-queries.md), for
  structural induction over query composition

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §5 (Definition 3 and following discussion,
  p. 125) and §6–6.3 (pp. 126–128), doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §3.1–3.3 (Figures 1–3 and 5),
  doi:10.1145/1031570.1031572.
- M. Budiu, T. Chajed, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP: Automatic Incremental View
  Maintenance for Rich Query Languages*, PVLDB 16(7) (2023), 1601–1614, §2.2.2 (Definition 2.7,
  p. 1603, closure of causal stream operators under composition), doi:10.14778/3587136.3587137.
  <https://www.vldb.org/pvldb/vol16/p1601-budiu.pdf>
- Finite-support closure of the positive bag relational algebra operators (`select`, `project`,
  `join`, `union`, `rename`): formalized in `Cslib.Databases.bagRelationalAlgebra`
  (`library/CSLibExt/Databases/BagRelationalAlgebra.lean`).
